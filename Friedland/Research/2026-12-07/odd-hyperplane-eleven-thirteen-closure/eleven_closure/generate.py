#!/usr/bin/env python3
"""Compact exact certificates for all required a=11 finite seeds.

The inherited literal local-map constructor and modular elimination are
preserved in local_schur_source.py. This driver saves actual factor data,
not large eliminated matrices. replay_independent.py is the acceptance
checker. The m=441 grid case is supplied by the pinned paper proof.
"""
from pathlib import Path
import hashlib
import json
import time
import numpy as np
import local_schur_source as src

HERE=Path(__file__).resolve().parent
OUT=HERE/'certificates'
WIDTHS=[11,12,15,16,17,20,23,26,31,36,45,60,85,144]

def det(M,p):
    A=np.array(M,dtype=np.int64,copy=True)%p
    d=1
    for j in range(len(A)):
        nz=np.flatnonzero(A[j:,j])
        if not len(nz):return 0
        i=j+int(nz[0])
        if i!=j:A[[j,i]]=A[[i,j]];d=-d
        pivot=int(A[j,j]);d=d*pivot%p
        A[j,j:]=A[j,j:]*pow(pivot,-1,p)%p
        A[j+1:,j:]=(A[j+1:,j:]-A[j+1:,j,None]*A[j,j:])%p
    return int(d%p)

def operators(B,p):
    X=np.asarray(B['first_basis'],dtype=np.int64)
    n=len(X)
    E,piv=src.rref(np.concatenate([X,np.eye(n,dtype=np.int64)],axis=1),p,n)
    assert len(piv)==n
    inv=E[:,n:]
    return ((X*np.asarray(B['t'])[None,:])@inv)%p,((X*np.asarray(B['s'])[None,:])@inv)%p

def one(m,p=1009,trial=0):
    start=time.monotonic();a=11;h=5+(m-5)%2;q=(m-h)//2
    den=a+2*m-2;r=(a*m*m+den-1)//den;k=r-a*q
    seed=202612071100000+m*100+trial
    rng=np.random.default_rng(seed)
    marks=[tuple(rng.integers(0,p,d,dtype=np.int64) for d in (a,h,h)) for _ in range(k)]
    C=np.asarray([row for f in marks for row in src.literal_rows(*f,a,h,True,range(h))],dtype=np.int64)%p
    K,free,cpiv=src.kernel(C,p);Z=K.shape[1]
    acc=np.zeros((0,Z),dtype=np.int64);blocks=[];ops=[];trace=[];draws=[]
    for b in range(q):
        for attempt in range(1000):
            X,xb=src.invertible(a,p,rng)
            B=dict(first_basis=X.tolist(),t=rng.choice(np.arange(1,p),a,replace=False).tolist(),
                   s=rng.choice(np.arange(1,p),a,replace=False).tolist(),
                   y_tails=rng.integers(0,p,(a,h)).tolist(),z_tails=rng.integers(0,p,(a,h)).tolist())
            op=operators(B,p)
            if all(det((op[0]@old[1]-old[1]@op[0])%p,p) and det((old[0]@op[1]-op[1]@old[0])%p,p) for old in ops):
                data,S=src.reduce_block(a,h,p,marks,K,B)
                new,piv=src.rref(np.concatenate([acc,S],axis=0),p)
                target=min(Z,len(acc)+4*k-a*(2*h-a+2))
                if len(piv)>=target:
                    acc=new[:len(piv)];break
        else:raise AssertionError(('could not choose head',m,b))
        blocks.append(B);ops.append(op);trace.append(len(acc));draws.append(attempt+1)
    assert len(acc)==Z
    cert=dict(schema='compact-actual-schur-v1',a=a,m=m,h=h,q=q,r=r,k=k,p=p,
              seed=seed,trial=trial,marks=[[v.tolist() for v in f] for f in marks],
              blocks=blocks,core_rank=len(cpiv),core_dimension=Z,rank_trace=trace,
              block_draws=draws,slack=r*den-a*m*m,
              cross_heads_at_same_prime=True,global_dense_jacobian_computed=False)
    raw=src.canonical(cert);name=f'a11_m{m}_p{p}.json';(OUT/name).write_text(raw)
    summary={x:cert[x] for x in ['a','m','h','q','r','k','p','core_rank','core_dimension','rank_trace','block_draws','slack']}
    summary.update(file=name,sha256=hashlib.sha256(raw.encode()).hexdigest(),seconds=round(time.monotonic()-start,3))
    print('GENERATED',json.dumps(summary),flush=True)
    return summary

def main():
    OUT.mkdir(exist_ok=True)
    rows=[one(m) for m in WIDTHS]
    (HERE/'generation_results.json').write_text(json.dumps(rows,indent=2)+'\n')
    print('ALL_GENERATED',len(rows),'blocks',sum(x['q'] for x in rows),flush=True)

if __name__=='__main__':main()
