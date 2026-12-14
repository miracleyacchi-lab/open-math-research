"""Replace the five pointwise panel goals by ordered list traversals.
The parameter values, row order, width, and field operations are unchanged.
"""
from pathlib import Path
from unit_names import unit_name
import argparse,json,re

def transform(src,c,t):
    a,h,k,b,r=(c[x] for x in ('a','h','k','border','d'))
    center=a*h*h
    key=f"{a}_{c['m']}"
    prod=f'Product{key}_{t}'
    pivot=unit_name(key,f'b{t}')+'.a' if key!='8_33' else f'c8_33_b{t}A'
    typ=f'LiteralParameterGlue.LE {a} {h} {k}'
    for p,n in [('p',b),('j',r)]:
        head=f'def {p} : Fin {n} → {typ} :=\n  let z : Array ({typ}) := #['
        if src.count(head)!=1:raise ValueError(p)
        src=src.replace(head,f'def {p}Tags : Array ({typ}) := Array.mk [',1)
        old='  fun i => z[i.val]?.getD '
        label=src.split(old,1)[1].split('\n')[0]
        src=src.replace(old+label,
              f'def {p}Default : {typ} := {label}\ndef {p} (i:Fin {n}) := {p}Tags[i.val]?.getD {p}Default',1)
    parts=[('p',b,b,'outer',pivot,'#[]','0',f'targetBits x 0 {b}'),
           ('p',b,b,'outer',prod+'_border.x','#[]','0',f'x &&& lanes {b} 1023'),
           ('p',b,center,'inner',prod+'_center.x','#[]','0',f'x &&& lanes {center} 1023'),
           ('j',r,b,'outer',prod+'_border.y','#[]',f'targetBits x 0 {b}','0'),
           ('j',r,center,'inner',prod+'_center.y','S',f'targetBits x 0 {center}',f'targetBits y 0 {center}')]
    old='  all_goals\n    unfold RowsAgree\n    decide +kernel\n'
    if src.count(old)!=1:raise ValueError('Unexpected panel goals')
    goals=''
    for p,n,w,axis,v,z,neg,pos in parts:
        y='y' if z=='S' else '_'
        goals+=f'''  · exact _root_.Friedland.PanelWalk.arrays (α:={typ})
      (fun e x {y} => _root_.Friedland.Word.Plane.compareLane {w}
        (panel C e ({axis} {h})) ({neg}) ({pos}))
      {p}Default {n} {p}Tags {v} {z} (by decide +kernel)
'''
    return 'import PanelWalk\n'+src.replace(old,goals)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('case')
    p.add_argument('index',type=int)
    p.add_argument('out',type=Path)
    a=p.parse_args()
    from emit_rows import HERE,decode
    from panel_source import source
    rec=decode(json.loads((HERE/'templates61.json').read_bytes())[a.case])
    prior=json.loads((HERE.parent/'records/integration/inverses61.json').read_bytes())['results'][a.case]
    n,src=list(source(a.case,rec,prior))[a.index]
    text=transform(src,rec['case'],a.index)
    with (a.out/(n+'.lean')).open('x') as f:f.write(text)
