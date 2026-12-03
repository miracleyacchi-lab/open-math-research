#!/usr/bin/env python3
"""Finite-field witnesses inside the linear box B=max(b+c,a+c,a+b).
Runs exact row reduction in F_101. For finite instances only; all-format
finite-grid theorem is proven symbolically in THEOREM_GENERAL.md.
"""
import json
from math import ceil
import numpy as np
P=101

def tangent_rank(a,b,c,r,X,Y,Z):
    A=np.zeros((a*b*c,r*(a+b+c)),dtype=np.int64)
    idx=np.arange(a*b*c).reshape(a,b,c)
    for t in range(r):
        ofs=t*(a+b+c)
        for i in range(a): A[idx[i,:,:].ravel(),ofs+i]=(Y[t,:,None]*Z[t,None,:]).ravel()%P
        for j in range(b): A[idx[:,j,:].ravel(),ofs+a+j]=(X[t,:,None]*Z[t,None,:]).ravel()%P
        for k in range(c): A[idx[:,:,k].ravel(),ofs+a+b+k]=(X[t,:,None]*Y[t,None,:]).ravel()%P
    row=0
    for col in range(A.shape[1]):
        if row==A.shape[0]:break
        nz=np.flatnonzero(A[row:,col])
        if not len(nz):continue
        sw=row+int(nz[0]);A[[row,sw],:]=A[[sw,row],:]
        inv=pow(int(A[row,col]),-1,P)
        factors=(A[row+1:,col]*inv)%P
        if col+1<A.shape[1]:
            A[row+1:,col+1:]=(A[row+1:,col+1:]-factors[:,None]*A[row,col+1:])%P
        A[row+1:,col]=0
        row+=1
    return row

def main():
    cases=[(4,m,m) for m in [3,4,5,6,7,8,9]]+[(7,m,m) for m in [7,8,9]]
    result=[]
    for a,b,c in cases:
        r=ceil(a*b*c/(a+b+c-2));B=max(a+b,a+c,b+c)
        rng=np.random.default_rng(a*100000+b*997+c)
        for attempt in range(1,12):
            X=rng.integers(0,B+1,(r,a),dtype=np.int64)
            Y=rng.integers(0,B+1,(r,b),dtype=np.int64)
            Z=rng.integers(0,B+1,(r,c),dtype=np.int64)
            rank=tangent_rank(a,b,c,r,X,Y,Z)
            if rank==a*b*c:break
        else:raise AssertionError((a,b,c,'not found'))
        rec=dict(format=[a,b,c],r=r,coordinate_bound=B,rank=rank,target=a*b*c,attempt=attempt)
        result.append(rec)
        print(rec,flush=True)
    with open('GENERAL_GRID_RESULTS.json','w') as f:json.dump(result,f,indent=2)
    print('GENERAL_LINEAR_GRID_FINITE_CERTIFICATES_ACCEPTED')
if __name__=='__main__':main()
