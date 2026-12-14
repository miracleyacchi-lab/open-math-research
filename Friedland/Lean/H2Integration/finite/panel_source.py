"""Bind tagged pivots to local tangent tables using two short factor tables.
One source per template. Imports already checked Schur rows and unit products.
"""
from unit_names import unit_name
from emit_rows import HERE,decode,vector,digest,sha,templates,matrices,inv,mul
import numpy as np
import argparse,json
from pathlib import Path

def code(a,h,v):
    n=a+2*(h+2)
    if v>=a*n:
        i,j=divmod(v-a*n,4)
        return f'.inr ({i},.'+('inl ' if j<2 else 'inr ')+str(j%2)+')'
    i,j=divmod(v,n)
    if j<a:return f'.inl ({i},.inl {j})'
    r,j=divmod(j-a,h+2)
    ax='.inl '+str(j) if j<2 else '.inr '+str(j-2)
    return f'.inl ({i},.inr (.'+('inl' if r==0 else 'inr')+f' ({ax})))'

def tagged(name,a,h,k,idx):
    xs=[code(a,h,v) for v in idx]
    return (f'def {name} : Fin {len(idx)} → LiteralParameterGlue.LE {a} {h} {k} :=\n'
            f'  let z : Array (LiteralParameterGlue.LE {a} {h} {k}) := #[\n    '+
            ',\n    '.join(xs)+']\n  fun i => z[i.val]?.getD ('+xs[0]+')\n')

def source(key,rec,prior):
    c=rec['case']
    a,h,k,n,b,q,d,seed=[c[t] for t in ('a','h','k','templates','border','q','d','seed')]
    marks,pure,_=templates(c)
    ms=np.zeros((k,a+2*h+4))
    ms[:,:a]=marks[:,:a]
    ms[:,a+2:a+h+2]=marks[:,a:a+h]
    ms[:,a+h+4:]=marks[:,a+h:]
    for i,(M,p,j,old) in enumerate(zip(matrices(a,h,k,marks,pure),rec['p'],rec['j'],prior['borders'],strict=True)):
        A=M[p,:b]
        V=inv(A)
        S=(M[j,b:]-mul(mul(M[j,:b],V),M[p,b:]))%1009
        assert [len(A),digest(A),digest(V),digest(S)]==old[:4]
        codevar=key+'_'+str(i)
        name='Panel'+codevar
        prod='Product'+codevar
        unit=unit_name(key,f'b{i}')
        ma,mv,cert=unit+'.a',unit+'.x',unit+'.proof'
        if key=='8_33':
            unit='Units'+str(81+i)
            cert=f'c8_33_b{i}'
            ma,mv=cert+'A',cert+'X'
        head=f'''import PanelSound
import {prod}_border
import {prod}_center
import {unit}

namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData.{name}
open Matrix LiteralParameterGlue HeadCoreFiniteKernel _root_.Friedland.Word.Numeric
set_option maxRecDepth 28000
set_option maxHeartbeats 28000000
def data : Array ℕ := {vector(np.vstack([pure[i],ms]),10)}
def C := readFactors {a} {h} {k} data
def S : Array ℕ := {vector(S,10)}
'''+tagged('p',a,h,k,p)+tagged('j',a,h,k,j)
        body=f'''
theorem factors_ok : C=gathered (a:={a}) (k:={k}) {h} {seed} ({i}:Fin {n}) (by decide) := by
  apply values_equal
  · rintro (t|t) l <;> revert t l <;> decide +kernel
  · rintro (t|t) (l|l) <;> revert t l <;> decide +kernel
  · rintro (t|t) (l|l) <;> revert t l <;> decide +kernel

theorem panel_ok :
    let D:=input {a} {q} {h} {k} {n} {seed} (by decide) (by decide)
    let M:=localMatrix D (rep (n:={n}) (by decide) ({i}:Fin {n}))
    LocalProducts (border (b:={b}) (c:={a*h*h}) M) (center (b:={b}) (c:={a*h*h}) M)
      (fun i => leCode (p i)) (fun i => leCode (j i)) (rectangle {d} {a*h*h} S) := by
  refine panel_certificate (a:={a}) (h:={h}) (k:={k}) (q:={q}) (r:={d}) (n:={n}) {seed} (by decide) (by decide) (by decide)
    ({i}:Fin {n}) (by decide) (by decide) p j C factors_ok
    S {ma} {mv} {prod}_border.a {prod}_border.x {prod}_center.x
      {prod}_border.y {prod}_center.y ?_ ?_ ?_ ?_ ?_ {cert}
      {prod}_border.proof {prod}_center.proof
  all_goals
    unfold RowsAgree
    decide +kernel
#print axioms factors_ok
#print axioms panel_ok
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData.{name}
'''
        yield name,head+body

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    ap=argparse.ArgumentParser()
    ap.add_argument('out',type=Path)
    ap.add_argument('keys',nargs='+')
    args=ap.parse_args()
    data=(HERE/'templates61.json').read_bytes()
    dec=json.loads(data)
    inv=json.loads((HERE.parent/'records/integration/inverses61.json').read_bytes())
    assert inv['certificate_file']==sha(data)
    for k in (dec if args.keys==['all'] else args.keys):
        for name,s in source(k,decode(dec[k]),inv['results'][k]):
            (args.out/(name+'.lean')).write_text(s)
            print(name,sha(s.encode()))

if __name__=='__main__':main()
