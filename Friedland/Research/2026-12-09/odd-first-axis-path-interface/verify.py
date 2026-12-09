#!/usr/bin/env python3
"""Exact finite-field checks of an odd-first-axis path support construction.
No search or rank-dependent resampling. Actual shared y,z, actual x components.
Requires numpy, numba; all arithmetic is exact in the stated prime field.
"""
import sys,time,hashlib
from math import gcd
import numpy as np
from numba import njit

@njit(cache=True)
def echelon(A,p):
    A=A.copy()%p
    n,m=A.shape;k=0;piv=np.empty(min(n,m),np.int64)
    inv=np.zeros(p,np.int64);inv[1]=1
    for i in range(2,p):inv[i]=p-(p//i)*inv[p%i]%p
    for c in range(m):
        j=k
        while j<n and A[j,c]==0:j+=1
        if j==n:continue
        for l in range(c,m):A[k,l],A[j,l]=A[j,l],A[k,l]
        t=inv[A[k,c]]
        for l in range(c,m):A[k,l]=A[k,l]*t%p
        for j in range(k+1,n):
            t=A[j,c]
            if t==0:continue
            for l in range(c,m):A[j,l]=(A[j,l]+(p-t)*A[k,l])%p
        piv[k]=c;k+=1
        if k==n:break
    return A,piv[:k]

def rank(A,p):
    if min(A.shape)==0:return 0
    return len(echelon(A,p)[1])

def kernel(A,p):
    n=A.shape[1]
    if A.shape[0]==0:return np.eye(n,dtype=np.int64)
    E,piv=echelon(A,p);free=np.setdiff1d(np.arange(n),piv)
    K=np.zeros((n,len(free)),np.int64);K[free,np.arange(len(free))]=1
    for i in range(len(piv)-1,-1,-1):K[piv[i]]=-(E[i]@K)%p
    assert not np.any(A@K%p)
    return K

def ceildiv(x,y): return -(-x//y)

def allocation(a,m):
    assert a%2==1 and m>=a>=15
    r=ceildiv(a*m*m,a+2*m-2);v=m*m-r;L=2*m-2
    dims=[3]+[2]*((a-3)//2)
    cuts=np.cumsum([0]+dims,dtype=np.int64)*v
    # Points with unit slots [jL,(j+1)L). The final partial slot is assigned
    # wholly to the last block. First cut gets 3 mixed labels, or none.
    n=ceildiv(a*v,L);pure=[[] for _ in dims];edges=[[] for _ in dims[:-1]]
    for j in range(n):
        left=j*L;right=min((j+1)*L,a*v)
        active=[i for i in range(len(dims)) if left<cuts[i+1] and right>cuts[i]]
        assert 1<=len(active)<=2
        if len(active)==1:pure[active[0]].append(j)
        else:edges[active[0]].append(j)
    q=v//L;t0=3*q
    if v%L:
        # Replace first boundary by exactly three labels starting at t0.
        for j in range(t0,t0+3):
            for P in pure:
                if j in P:P.remove(j)
            for S in edges:
                if j in S:S.remove(j)
        edges[0]=list(range(t0,t0+3))
    assert len(pure[0])==t0
    flat=[j for P in pure+edges for j in P]
    assert len(flat)==len(set(flat))==n and set(flat)==set(range(n))
    assert n<=r
    assert all(2<=len(pure[i])<=m for i in range(1,len(dims)))
    for i in range(1,len(dims)):
        inc=len(edges[i-1])+(len(edges[i]) if i<len(edges) else 0)
        assert len(pure[i])+inc<=m
    assert m>=2*q+1 and (not v%L or m>=2*(q+1)+1)
    return r,v,L,dims,pure,edges

def arm(G,x):
    return np.concatenate([int(t)*G for t in x],axis=1)

def run(a,m,p,distinct=False):
    r,v,L,dims,pure,edges=allocation(a,m)
    rng=np.random.default_rng(20261209*1000000+a*10000+m)
    # Same deterministic integer factors at both primes.
    Y=rng.integers(1,997,(r,m),dtype=np.int64);Z=rng.integers(1,997,(r,m),dtype=np.int64)
    H=np.einsum('ij,ik->ijk',Y,Z).reshape(r,m*m)%p
    K=kernel(H,p)
    if K.shape[1]!=v:
        print('RADIAL_SHORTFALL',a,m,p,K.shape[1],v,flush=True);return
    C=K.reshape(m,m,v)
    # Drop one coordinate in each gradient vector; nonzero marked coordinate
    # and radial vanishing uniquely reconstruct it.
    G=[np.vstack(((np.einsum('jkv,k->jv',C,Z[i])%p)[1:],(np.einsum('j,jkv->kv',Y[i],C)%p)[1:])) for i in range(r)]
    X=rng.integers(1,997,(r,a),dtype=np.int64)
    # Use disjoint actual block supports. Extra radial-only labels have x=0.
    Xactual=np.zeros_like(X)
    off=0;blocks=[];t0=time.monotonic()
    for i,d in enumerate(dims):
        own=pure[i];left=edges[i-1] if i else [];right=edges[i] if i<len(edges) else []
        for j in own+left+right:Xactual[j,off:off+d]=X[j,off:off+d]
        if d==2 and distinct:
            # One predetermined new parameterization, not a resample on rank.
            labels=own+left+right
            slopes=rng.choice(np.arange(1,997,dtype=np.int64),len(labels),replace=False)
            Xactual[labels,off]=1;Xactual[labels,off+1]=slopes
        A=np.vstack([arm(G[j],Xactual[j,off:off+d]) for j in own])%p
        Q=kernel(A,p);want=max(0,d*v-len(own)*L)
        Mleft=np.vstack([arm(G[j],Xactual[j,off:off+d]) for j in left])@Q%p if left else np.zeros((0,Q.shape[1]),np.int64)
        Mright=np.vstack([arm(G[j],Xactual[j,off:off+d]) for j in right])@Q%p if right else np.zeros((0,Q.shape[1]),np.int64)
        b=(Q.shape[1],want,rank(Mleft,p),rank(Mright,p),rank(np.vstack((Mleft,Mright)),p));blocks.append((Mleft,Mright,b))
        if d==2 and Q.shape[1]!=want:
            slopes=[(int(x[1])*pow(int(x[0]),-1,p))%p for x in Xactual[own,off:off+d]]
            print('LOCAL_SHORTFALL',a,m,p,i,'dim',Q.shape[1],'expected',want,'repeated',len(slopes)-len(set(slopes)),flush=True)
        off+=d
    U=blocks[0][1];dead=U.shape[1]-rank(U,p)
    trace=[(U.shape[1],rank(U,p),dead)]
    # Keep only an independent image basis. Dead prefix directions can never
    # be repaired by later blocks, so track them separately.
    if U.shape[1]:U=U[:,echelon(U,p)[1]]
    for i in range(1,len(dims)):
        ML,MR,b=blocks[i]
        N=kernel(np.c_[U,ML],p)
        Vnew=MR@N[U.shape[1]:]%p
        out=rank(Vnew,p);dead+=N.shape[1]-out
        trace.append((N.shape[1],out,dead))
        U=Vnew[:,echelon(Vnew,p)[1]] if out else np.zeros((MR.shape[0],0),np.int64)
    sha=hashlib.sha256(b''.join(x.astype('<i8').tobytes() for x in (Xactual,Y,Z))).hexdigest()
    print('CHAIN_DISTINCT' if distinct else 'CHAIN',a,m,'p',p,'r',r,'slack',r*(a+2*m-2)-a*m*m,'pure',[len(t) for t in pure],'edges',[len(t) for t in edges],'blocks',[b[2] for b in blocks],'trace',trace,'CORANK',dead,'factor_sha',sha,'seconds',round(time.monotonic()-t0,2),flush=True)

if __name__=='__main__':
    distinct='--distinct' in sys.argv; cases=[tuple(map(int,s.split(','))) for s in sys.argv[1:] if s!='--distinct'] or [(15,15),(15,16),(17,17),(17,18),(17,19),(23,24)]
    for a,m in cases:
        for p in (1009,1013):run(a,m,p,distinct)
