#!/usr/bin/env python3
"""F035: exact finite-field regression for diagonal-block global perturbation.
The arbitrary-dimensional result is proved separately; these are regressions.
Requires numpy and numba. Run: python friedland_global_diagonal_perturbation.py
"""
import numpy as np
from numba import njit

@njit
def rank(A,p,inv):
    A=A.copy(); m,n=A.shape; r=0
    for j in range(n):
        if r==m: break
        i=r
        while i<m and A[i,j]==0: i+=1
        if i==m: continue
        for l in range(j,n): A[i,l],A[r,l]=A[r,l],A[i,l]
        v=inv[A[r,j]]
        for l in range(j,n): A[r,l]=A[r,l]*v%p
        for i in range(r+1,m):
            v=A[i,j]
            if v!=0:
                for l in range(j,n): A[i,l]=(A[i,l]-v*A[r,l])%p
        r+=1
    return r

def nullbasis(A,p):
    old=A.copy(); A=A.copy(); m,n=A.shape; piv=[]; r=0
    for j in range(n):
        if r==m: break
        good=np.flatnonzero(A[r:,j])
        if not len(good): continue
        i=r+int(good[0]); A[[i,r]]=A[[r,i]]
        A[r,:]=A[r,:]*pow(int(A[r,j]),-1,p)%p
        v=A[:,j].copy(); v[r]=0
        A=(A-v[:,None]*A[r,:])%p
        piv.append(j); r+=1
    free=[j for j in range(n) if j not in piv]
    N=np.zeros((n,len(free)),dtype=np.int64)
    for k,j in enumerate(free):
        N[j,k]=1; N[piv,k]=(-A[:r,j])%p
    assert not np.any(old@N%p)
    return N

def case(k,A,B,c,p,check_full=True):
    a,b,r=k*A,k*B,k*A*B
    assert 1<=c<=A+B+(A+B-2)//(k-1) and p>r
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    z=np.array([[pow(t+1,l,p) for l in range(c)] for t in range(r)],dtype=np.int64).reshape(k,A,B,c)
    w=max(0,c-A-B)
    missing=[(g,h) for g in range(k) for h in range(k) if g!=h]
    index={gh:q for q,gh in enumerate(missing)}
    rng=np.random.default_rng(4212026+k*1000+A*100+B*10+c+p)
    for attempt in range(1,51):
        P=rng.integers(0,p,size=(k,A,B,k),dtype=np.int64)
        Q=rng.integers(0,p,size=(k,A,B,k),dtype=np.int64)
        for g in range(k): P[g,:,:,g]=0; Q[g,:,:,g]=0
        good=True
        for i in range(A):
            for j in range(B):
                N={}
                for g,h in missing:
                    constraints=np.concatenate((z[g,i,:,:],z[h,:,j,:]),axis=0)
                    N[g,h]=nullbasis(constraints,p)
                    assert N[g,h].shape==(c,w)
                M=np.zeros((k*(A+B-2),len(missing)*w),dtype=np.int64); e=0
                for h in range(k):
                    for jp in range(B):
                        if jp==j: continue
                        for g in range(k):
                            if g==h: continue
                            idx=index[g,h]*w
                            M[e,idx:idx+w]=((P[h,i,jp,g]-P[h,i,j,g])*(z[h,i,jp]@N[g,h]))%p
                        e+=1
                for g in range(k):
                    for ip in range(A):
                        if ip==i: continue
                        for h in range(k):
                            if g==h: continue
                            idx=index[g,h]*w
                            M[e,idx:idx+w]=((Q[g,ip,j,h]-Q[g,i,j,h])*(z[g,ip,j]@N[g,h]))%p
                        e+=1
                assert e==len(M)
                if rank(M,p,inv)!=len(missing)*w: good=False; break
            if not good: break
        if good: break
    else: raise AssertionError('first-order search failed')
    print(f'FIRST_ORDER k={k} A={A} B={B} c={c} p={p} positions={A*B} each_cols={len(missing)*w} attempt={attempt}',flush=True)
    if not check_full: return
    for eps in range(1,11):
        J=np.zeros((a*b*c,r*(a+b+c)),dtype=np.int64)
        V=J.reshape(a,b,c,-1)
        for g in range(k):
            for i in range(A):
                for j in range(B):
                    t=(g*A+i)*B+j; x=np.zeros(a,dtype=np.int64); y=np.zeros(b,dtype=np.int64)
                    x[g*A+i]=1; y[g*B+j]=1
                    for h in range(k):
                        if h!=g:
                            x[h*A+i]=eps*P[g,i,j,h]%p
                            y[h*B+j]=eps*Q[g,i,j,h]%p
                    zz=z[g,i,j];off=t*(a+b+c)
                    yz=y[:,None]*zz[None,:]%p; xz=x[:,None]*zz[None,:]%p; xy=x[:,None]*y[None,:]%p
                    for u in range(a): V[u,:,:,off+u]=yz
                    for v in range(b): V[:,v,:,off+a+v]=xz
                    for l in range(c): V[:,:,l,off+a+b+l]=xy
        got=rank(J,p,inv)
        if got==a*b*c: break
    else: raise AssertionError(('direct rank failure',k,A,B,c,got))
    expected=(a*b*c+a+b+c-3)//(a+b+c-2)
    print(f'FULL shape={a}x{b}x{c} p={p} r={r} expected={expected} rank={got}/{a*b*c} J={J.shape} eps={eps}',flush=True)

if __name__=='__main__':
    cases=[(2,2,2,6),(2,2,3,8),(3,2,2,5),(3,2,3,6),(3,2,4,8),(3,3,3,8),(4,2,3,6),(5,1,5,7)]
    for v in cases: case(*v,1009)
    for v in [(3,3,3,8),(4,2,3,6)]: case(*v,1013)
    for v in [(3,5,5,14),(3,7,7,20),(4,4,4,10),(5,5,5,12),(6,6,6,14),(8,5,4,10),(10,8,3,12)]: case(*v,1009,check_full=False)
    print('ALL_GLOBAL_PERTURBATION_REGRESSIONS_PASSED',flush=True)
