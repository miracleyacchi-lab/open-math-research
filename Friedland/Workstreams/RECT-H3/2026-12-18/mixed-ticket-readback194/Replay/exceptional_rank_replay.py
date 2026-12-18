#!/usr/bin/env python3
"""Reproduce exact modular witnesses for original two-ticket middle seats.

These are numeric witnesses, not Lean certificates: the normalization
and physical column identities still require a proof. No ambient tensor
or joint rank is tested by this script.
"""
import argparse, hashlib,json,sys
from pathlib import Path
import numpy as np

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('repo',type=Path)
p.add_argument('out',type=Path)
p.add_argument('--lean-out',type=Path)
p.add_argument('--coverage-dir',type=Path,default=Path('/tmp/h3-w189-coverage'))
x=p.parse_args()
sys.path.insert(0,str(x.coverage_dir))
from paired_roster_catalog155 import read_pin,receipts
U=65521

def eye(n):
    return np.eye(n,dtype=np.int64)

def product(A,B):
    assert A.shape[1]==B.shape[0] and A.shape[1]*(U-1)**2<2**63
    return (A@B)%U

def elim(A,right=None):
    n=len(A)
    assert A.shape==(n,n)
    M=A.copy() if right is None else np.hstack((A,right)).copy()
    det=1
    for i in range(n):
        js=np.flatnonzero(M[i:,i])
        if not len(js):
            raise ValueError('singular fixed pivot')
        j=i+int(js[0])
        if j!=i:
            M[[i,j]]=M[[j,i]]
            det=-det
        v=int(M[i,i])
        det=det*v%U
        M[i]=(M[i]*pow(v,-1,U))%U
        f=M[:,i].copy();f[i]=0
        M=(M-f[:,None]*M[i])%U
    assert np.array_equal(eye(n),M[:,:n])
    return det, M[:,n:]

def normalized(A):
    n,w=A.shape
    assert n<=w
    P,D=A[:,:n],A[:,n:]
    d,inv=elim(P,eye(n))
    assert np.array_equal(product(P,inv),eye(n))
    Q=np.vstack((-product(inv,D)%U,eye(w-n)))
    assert not np.any(product(A,Q))
    return d,Q

def compute(T,g,i):
    a,b,c,r=(T[k] for k in ('a','b','c','rank'))
    m=T['owner_counts']; starts=[sum(m[:i]) for i in range(a)]
    S=T['receivers'][g]['slots'][i]
    tickets=S['tickets']
    assert sum(t['combination'] is not None for t in tickets)==2
    for seed in range(1,129):
        raw=np.fromiter((seed*pow(48271,j+1,2147483647)%2147483647%U for j in range(r*b)),
                        dtype=np.int64,count=r*b).reshape(r,b)
        def owner(i): return raw[starts[i]:starts[i]+m[i]]
        try:
            d0,q0=normalized(owner(g))
            ranks=[]; tags=[]; ds=[]
            for t in tickets:
                eval_,o=t['eval'],t['owner']
                pure=[eval_,*t['pure']]
                ranks.append(raw[pure])
                tags.extend((k,eval_) for k in pure)
                if t['combination'] is not None:
                    h=t['combination']; wrap=(o+1)%a
                    d1,q1=normalized(owner(wrap))
                    d2,q2=normalized(product(owner(o),q1).T)
                    d3,q3=normalized(q2[[j-starts[o] for j in h['earlier']]])
                    ds.append([o,wrap,d1,d2,d3])
                    W=product(q2[[j-starts[o] for j in h['core']]],q3)
                    assert W.shape==(len(h['core']),h['dimension'])
                    ranks.append(product(W.T,raw[h['core']]))
                    tags.extend((None,eval_) for _ in range(h['dimension']))
            ranks.append(raw[S['completion']])
            tags.extend((k,k) for k in S['completion'])
            A=product(np.concatenate(ranks),q0)
            d,J=elim(A,eye(len(A)))
            assert np.array_equal(product(A,J),eye(len(A)))
        except ValueError:
            continue
        assert d
        q=dict(format=[a,b,c,r],receiver=g,seat=i,seed=seed,prime=U,
                    det=d,chart_dets=[d0,*ds],columns=tags,
                    matrix_sha256=hashlib.sha256(A.astype('<i8').tobytes()).hexdigest())
        if x.lean_out is not None: emit(q,A,J)
        return q
    raise AssertionError(('no nonzero witness at fixed chart orders',a,b,c,g,i))

def emit(q,A,J):
    a,b,c,_=q['format']
    name=f'OverlapNumericA{a}B{b}C{c}R{q["receiver"]}S{q["seat"]}'
    n=A.shape[0]
    def digits(A):
        return '#[\n'+',\n'.join('  #['+','.join(map(str,row))+']' for row in A.tolist())+'\n]'
    x.lean_out.mkdir(parents=True,exist_ok=True)
    (x.lean_out/(name+'.lean')).write_text(f"""import TwoTicketNumeric188
import TwoTicketNormalize188

namespace RectangularH3.SmallWide.Split188.{name}
open Matrix RectangularH3.SmallWide.Split186

def normalizedMatrix : Digits := {digits(A)}
def normalizedInverse : Digits := {digits(J)}

set_option maxHeartbeats 5000000 in
private theorem inverseCheck : ∀ i j : Fin {n},
    checkMul {n} normalizedMatrix normalizedInverse i.val j.val =
      if i = j then 1 else 0 := by
  decide +kernel

theorem normalized_rank :
    (matrixOf normalizedMatrix : Matrix (Fin {n}) (Fin {n}) Q).det ≠ 0 := by
  have : Fact (1 < (65521 : Nat)) := ⟨by decide⟩
  exact det_ne_of_rightInverse (check_inverse_sound normalizedMatrix normalizedInverse inverseCheck)

#print axioms normalized_rank
end RectangularH3.SmallWide.Split188.{name}
""")

pin,cases,library=read_pin(x.repo)
report=[]
for a,b,t in cases:
    T=receipts(pin,a,b,t,library)
    for R in T['receivers']:
        for i,S in enumerate(R['slots']):
            if sum(v['combination'] is not None for v in S['tickets'])==2:
                result=compute(T,R['g'],i)
                report.append(result)
                print(result['format'],result['receiver'],i,result['seed'],result['det'],flush=True)

assert len(report)==28
expected={36:None,37:2200}
for q in report:
    if q['format']==[17,71,128,722] and q['receiver']==1:
        assert q['seed']==1 and (expected[q['seat']] is None or q['det']==expected[q['seat']])
x.out.write_text(json.dumps(report,indent=2)+'\n')
