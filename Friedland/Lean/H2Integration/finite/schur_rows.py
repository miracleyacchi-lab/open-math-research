"""Reconstruct both rectangular products of each archived Schur pivot.

Uses A=M[p,:b], B=M[j,:b], X=M[p,b:] and H=B*A^{-1}.
The two checks test H*A=B and H*X=M[j,b:]-S modulo 1009.
The proof of an equality to a literal array is separate from identifying
that array with the evaluation of the original parameterized matrix.
"""
from emit_rows import HERE,decode,templates,matrices,digest,inv,mul,vector,sha
from pathlib import Path
from compact_units import masks
import argparse,json

def inputs(key,rec,prior):
    c=rec['case']
    a,h,k,b=(c[n] for n in ('a','h','k','border'))
    marks,pure,_=templates(c)
    assert key==str(a)+'_'+str(c['m'])
    for i,(M,p,j,old) in enumerate(zip(matrices(a,h,k,marks,pure),rec['p'],rec['j'],prior['borders'],strict=True)):
        A=M[p,:b]
        X=M[p,b:]
        B=M[j,:b]
        V=inv(A)
        assert [len(A),digest(A),digest(V)]==old[:3]
        H=mul(B,V)
        S=(M[j,b:]-mul(H,X))%1009
        assert digest(S)==old[3]
        assert (mul(H,A)==B).all()
        for part,R,Y in [('border',A,(-B)%1009),('center',X,(S-M[j,b:])%1009)]:
            assert ((mul(H,R)+Y)%1009==0).all()
            assert all((Z>=0).all() and (Z<1009).all() and (Z==Z.astype(int)).all() for Z in (H,R,Y))
            yield i,part,H,R,Y,S

def render(name,H,X,Y):
    u,v=H.shape
    w=X.shape[1]
    assert X.shape==(v,w) and Y.shape==(u,w) and v<=262144
    # Expand the right rows only. Targets are represented by normalized
    # ten-bit digits, ensuring the same integer identity is checked in Lean.
    steps=''.join(f'  let y := (y ||| (y <<< {s})) &&& {hex(m)}\n' for s,m in masks(w))
    return (f'import RectRows\nnamespace Friedland.Word.Numeric.{name}\n'
            'set_option maxRecDepth 24000\nset_option maxHeartbeats 14000000\n'
            f'def expand (y:Nat) : Nat :=\n{steps}  y\n'
            f'def a : Array Nat := {vector(H,10)}\n'
            f'def x : Array Nat := ({vector(X,10)} : Array Nat).map expand\n'
            f'def y : Array Nat := {vector(Y,10)}\n'
            f'theorem proof : productCheck {u} {v} {w} a x y = true := by decide +kernel\n'
            f'#print axioms proof\nend Friedland.Word.Numeric.{name}\n')

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    ap=argparse.ArgumentParser()
    ap.add_argument('out',type=Path)
    ap.add_argument('keys',nargs='+')
    ap.add_argument('--audit-only',action='store_true')
    args=ap.parse_args()
    keys=args.keys
    data=json.loads((HERE/'templates61.json').read_bytes())
    prior=json.loads((HERE.parent/'records/integration/inverses61.json').read_bytes())
    assert prior['certificate_file']==sha((HERE/'templates61.json').read_bytes())
    if keys==['all']:keys=list(data)
    assert len(keys)==len(set(keys))
    args.out.mkdir(exist_ok=True,parents=True)
    results={}
    for k in keys:
        for i,t,H,X,Y,S in inputs(k,decode(data[k]),prior['results'][k]):
            name=f'Product{k}_{i}_{t}'
            item=dict(u=len(H),v=len(X),w=X.shape[1],H=digest(H),X=digest(X),Y=digest(Y),S=digest(S))
            if not args.audit_only:
                raw=render(name,H,X,Y).encode()
                (args.out/(name+'.lean')).write_bytes(raw)
                item.update(bytes=len(raw),source=sha(raw))
            results[name]=item
    (args.out/'schur.json').write_text(json.dumps(results,indent=2)+'\n')
    print(len(results),'Schur products with prior inverse and Schur hashes matched')
if __name__=='__main__': main()
