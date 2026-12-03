#!/usr/bin/env python3
"""Independent, reproducible GF(101) witnesses for the first-axis-4 robust open condition.
Numerical finite-field checks support (but do not replace) the all-m polynomial proof.
"""
from __future__ import annotations
import json
from math import ceil
import numpy as np
P=101

def rref(A):
    A=np.array(A,dtype=np.int64,copy=True)%P
    R,C=A.shape
    pivots=[];j=0
    for k in range(R):
        while j<C and not np.any(A[k:,j]):j+=1
        if j>=C:break
        l=k+int(np.flatnonzero(A[k:,j])[0]);A[[k,l]]=A[[l,k]]
        A[k]=(A[k]*pow(int(A[k,j]),-1,P))%P
        inds=np.flatnonzero(A[:,j]);inds=inds[inds!=k]
        if inds.size:
            A[inds]=(A[inds]-A[inds,j,None]*A[k,None,:])%P
        pivots.append(j);j+=1
    return A,pivots

def normal(A):
    R,pivots=rref(A)
    if len(pivots)!=A.shape[0]:return None
    free=list(set(range(A.shape[1]))-set(pivots))
    if len(free)!=1:return None
    j=free[0];v=np.zeros(A.shape[1],dtype=np.int64);v[j]=1
    for k,p in enumerate(pivots):v[p]=(-R[k,j])%P
    return v

def full_tangent(X,Y,Z):
    r,m=Y.shape
    assert X.shape==(r,4) and Z.shape==(r,m)
    A=np.zeros((4*m*m, r*(4+2*m)),dtype=np.int64)
    rows=np.arange(4*m*m).reshape(4,m,m)
    for t in range(r):
        start=t*(4+2*m)
        for i in range(4):A[rows[i,:,:].ravel(),start+i]=(Y[t,:,None]*Z[t,None,:]).ravel()%P
        for j in range(m):A[rows[:,j,:].ravel(),start+4+j]=(X[t,:,None]*Z[t,None,:]).ravel()%P
        for k in range(m):A[rows[:,:,k].ravel(),start+4+m+k]=(X[t,:,None]*Y[t,None,:]).ravel()%P
    return len(rref(A)[1])

def projected_normal(X,Y):
    # Projection (x_2,x_3) onto a fixed two-dimensional quotient
    B=np.einsum('ti,tj->tij',X[:,2:],Y).reshape(len(X),-1)%P
    v=normal(B)
    if v is None:return None
    mat=v.reshape(2,Y.shape[1]);return len(rref(mat)[1])

def run():
    result=[]
    for m in range(3,12):
        n=2*m-1;limit=2*m+6
        seed=875312+m
        rng=np.random.default_rng(seed)
        for attempt in range(1,31):
            X=rng.integers(0,limit+1,(n,4),dtype=np.int64)
            Y=rng.integers(0,limit+1,(n,m),dtype=np.int64)
            Z=rng.integers(0,limit+1,(n,m),dtype=np.int64)
            a=projected_normal(X,Y)
            b=projected_normal(X,Z)
            if a==2 and b==2 and full_tangent(X,Y,Z)==4*m*m:break
        else:raise AssertionError(f'robust witness not found m={m}')
        result.append({'m':m,'r':n,'coordinate_cap':limit,'attempt':attempt,'modulus':P,
                       'full_tangent_rank':4*m*m,'projected_Y_codim':1,
                       'projected_Z_codim':1,'normal_Y_rank':a,'normal_Z_rank':b})
        print(result[-1],flush=True)
    return result

if __name__=='__main__':
    out=run()
    with open('RESULTS.json','w') as f:json.dump(out,f,indent=2)
    print('A4_ROBUST_FINITE_FIELD_WITNESSES_ACCEPTED')
