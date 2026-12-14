"""Balanced proofs of bounded predicates over Fin n, preserving the indices."""
from pathlib import Path
import argparse

def certify(name,n,body,limit=32):
    if n<0 or limit<1 or not name.isidentifier():raise ValueError((name,n,limit))
    ns='_root_.Friedland.FinIntervals'
    pred=name+'Row'
    text=[f'def {pred} (i:Fin {n}) : Prop :=\n  {body}\n']
    def sub(start,count):
        label=f'{name}From{start}Len{count}'
        h=f'{ns}.holds {pred} {start} {count} (by decide)'
        if count<=limit:
            proof=f'by\n  unfold {ns}.holds {pred}\n  decide +kernel'
        else:
            k=count//2
            a=sub(start,k)
            b=sub(start+k,count-k)
            proof=f'{ns}.join {pred} {start} {k} {count-k} (by decide) {a} {b}'
        text.append(f'theorem {label} : {h} := {proof}\n')
        return label
    root=sub(0,n)
    text.append(f'theorem {name} : ∀ i,{pred} i := {ns}.close {pred} (by decide) {root}\n')
    text.append(f'#print axioms {name}\n')
    return ''.join(text)

def split_panels(src,case,index,limit):
    a,h,b,r,n=(case[k] for k in ('a','h','border','d','templates'))
    key=f"{a}_{case['m']}"
    t=key+'_'+str(index)
    prod='Product'+t
    c=a*h*h
    from unit_names import unit_name
    left=unit_name(key,f'b{index}')+'.a' if key!='8_33' else f'c8_33_b{index}A'
    pieces=[('laneA',b,b,'p','outer','0',f'thin {b} {left} i'),
            ('laneX',b,b,'p','outer','0',f'wide {b} {prod}_border.x i'),
            ('laneCenter',b,c,'p','inner','0',f'wide {c} {prod}_center.x i'),
            ('laneY',r,b,'j','outer',f'thin {b} {prod}_border.y i','0'),
            ('laneBottom',r,c,'j','inner',f'thin {c} {prod}_center.y i',f'thin {c} S i')]
    body=''
    for label,size,width,rows,axis,neg,pos in pieces:
        expression=(f'_root_.Friedland.Word.Plane.compareLane {width} '
                    f'(panel C ({rows} i) ({axis} {h})) ({neg}) ({pos})=true')
        body+=certify(label,size,expression,limit)
    old='  all_goals\n    unfold RowsAgree\n    decide +kernel\n'
    if src.count(old)!=1 or src.count('theorem panel_ok')!=1:raise ValueError(t)
    return ('import FinIntervals\n'+src.replace('theorem panel_ok',body+'\ntheorem panel_ok')
            .replace(old,''.join(f'  · exact {q[0]}\n' for q in pieces)))

def split_weights(src,case,limit):
    from unit_names import unit_name
    a,n=case['a'],case['N']
    k=f"{a}_{case['m']}"
    last=unit_name(k,'last')+'.a' if k!='8_33' else 'c8_33_lastA'
    body=f'''let p:=bot i
  let x:=targetBits ((R (template p.1))[p.2.val]?.getD 0) 0 {n}
  let y:=targetBits ({last}[i.val]?.getD 0) 0 {n}
  ∀ l:Fin {a},checkSlice {n} x y (mask l) (multiplier p.1 l)=true'''
    old=f'theorem products : weightedRows label mask R template bot {last} := by decide +kernel'
    if src.count(old)!=1:raise ValueError(k)
    return 'import FinIntervals\n'+src.replace(old,certify('weightRange',n,body,limit)+old.split(':=')[0]+':= weightRange')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('key')
    ap.add_argument('dest',type=Path)
    ap.add_argument('--length',type=int,default=32)
    args=ap.parse_args()
    from emit_rows import HERE,decode
    import json
    from panel_source import source
    from weight_source import render
    t,c,inv=[json.loads(f.read_bytes()) for f in (HERE/'templates61.json',HERE/'core61.json',
          HERE.parent/'records/integration/inverses61.json')]
    r=decode(t[args.key])
    prior=inv['results'][args.key]
    args.dest.mkdir(parents=True,exist_ok=True)
    for i,(n,s) in enumerate(source(args.key,r,prior)):
        with (args.dest/(n+'.lean')).open('x') as f:
            f.write(split_panels(s,r['case'],i,args.length))
    weights=render(args.key,r,decode(c[args.key]),prior)
    with (args.dest/('Weight'+args.key+'.lean')).open('x') as f:
        f.write(split_weights(weights,r['case'],args.length))
