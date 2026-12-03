#!/usr/bin/env python3
"""Probe the global first-order sufficient condition for arbitrary supports.
Exact finite-field arithmetic. Failure is not a counterexample to Friedland.
"""
import numpy as np
from friedland_global_diagonal_perturbation import rank,nullbasis

def balanced(a,b,r):
    S=[]; shift=0
    for i in range(a):
        d=r//a+(i<r%a)
        S.extend((i,(shift+j)%b) for j in range(d)); shift+=d
    assert len(set(S))==r
    return sorted(S)

def switch(S,rng,nsteps):
    S=list(S); U=set(S)
    for _ in range(nsteps):
        p,q=map(int,rng.integers(len(S),size=2))
        i,j=S[p]; k,l=S[q]
        if i==k or j==l or (i,l) in U or (k,j) in U: continue
        U.remove((i,j));U.remove((k,l));U.add((i,l));U.add((k,j));S[p]=(i,l);S[q]=(k,j)
    return sorted(S)

def probe(a,b,c,p=1009):
    r=(a*b*c+a+b+c-3)//(a+b+c-2)
    rng=np.random.default_rng(20261202+a*10000+b*100+c)
    S0=balanced(a,b,r); inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    z=np.array([[pow(t+1,l,p) for l in range(c)] for t in range(r)],dtype=np.int64)
    results=[]
    for mode in ['consecutive','switched']:
        for attempt in range(1,4):
            S=S0 if mode=='consecutive' else switch(S0,rng,20*r*attempt)
            index={cell:t for t,cell in enumerate(S)}
            row=[[t for t,(i,j) in enumerate(S) if i==ii] for ii in range(a)]
            col=[[t for t,(i,j) in enumerate(S) if j==jj] for jj in range(b)]
            N={}; offsets={}; D=0
            for i in range(a):
                for j in range(b):
                    if (i,j) in index: continue
                    N[i,j]=nullbasis(z[row[i]+col[j],:],p)
                    offsets[i,j]=D;D+=N[i,j].shape[1]
            E=sum(len(v)*(len(v)-1) for v in row+col)
            slack=r*(a+b+c-2)-a*b*c
            loss=sum(max(0,len(row[i])+len(col[j])-c) for i,j in N)
            assert E-D==slack-loss
            P=rng.integers(0,p,size=(r,a),dtype=np.int64);Q=rng.integers(0,p,size=(r,b),dtype=np.int64)
            M=np.zeros((E,D),dtype=np.int64); e=0
            for s,(i,j) in enumerate(S):
                for t in row[i]:
                    if t==s:continue
                    for l in range(a):
                        if (l,j) in index:continue
                        K=N[l,j];off=offsets[l,j]
                        M[e,off:off+K.shape[1]]=(P[t,l]-P[s,l])*(z[t]@K)%p
                    e+=1
                for t in col[j]:
                    if t==s:continue
                    for k in range(b):
                        if (i,k) in index:continue
                        K=N[i,k];off=offsets[i,k]
                        M[e,off:off+K.shape[1]]=(Q[t,k]-Q[s,k])*(z[t]@K)%p
                    e+=1
            assert e==E
            rk=rank(M,p,inv)
            results.append((mode,attempt,rk))
            if rk==D: break
        if rk==D: break
    print(f'{a}x{b}x{c} r={r} residual={D} eq={E} slack={slack} overcoverage={loss} {results}',flush=True)
    if rk==D and (a,b,c) in [(6,6,6),(7,8,9),(8,9,10)]:
        for eps in range(1,11):
            J=np.zeros((a*b*c,r*(a+b+c)),dtype=np.int64);V=J.reshape(a,b,c,-1)
            for t,(i,j) in enumerate(S):
                x=eps*P[t,:]%p; y=eps*Q[t,:]%p
                x[i]=(x[i]+1)%p; y[j]=(y[j]+1)%p
                zz=z[t];off=t*(a+b+c)
                yz=y[:,None]*zz[None,:]%p; xz=x[:,None]*zz[None,:]%p; xy=x[:,None]*y[None,:]%p
                for u in range(a): V[u,:,:,off+u]=yz
                for v in range(b): V[:,v,:,off+a+v]=xz
                for l in range(c): V[:,:,l,off+a+b+l]=xy
            rr=rank(J,p,inv)
            if rr==a*b*c: break
        assert rr==a*b*c
        print(f'  DIRECT_FULL {a}x{b}x{c} r={r} p={p} rank={rr}/{a*b*c} eps={eps}',flush=True)
    return rk==D

if __name__=='__main__':
    cases=[(3,3,3),(3,5,5),(5,5,5),(6,6,6),(7,8,9),(8,9,10),(9,10,11),(10,10,10),(7,9,14),(10,12,13),(10,11,20),(12,12,12),(5,12,23),(5,15,35),(6,18,49)]
    total=sum(probe(*v) for v in cases)
    print(f'FIRST_ORDER_FULL {total}/{len(cases)} (finite tests only)',flush=True)
