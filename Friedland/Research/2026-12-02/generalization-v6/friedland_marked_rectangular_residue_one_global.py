#!/usr/bin/env python3
"""Independent finite GF(101) whole-tensor tangent audit for the shifted rectangular family.
Randomized exact finite-field specialization, NOT proof for all n,t or Lean kernel check.
"""
import argparse,json,time,random
import numpy as np
from numba import njit

@njit(cache=True)
def rank_exact(M,p):
    nr,nc=M.shape
    r=0
    for j in range(nc):
        if r==nr:break
        ix=r
        while ix<nr and M[ix,j]%p==0:ix+=1
        if ix==nr:continue
        if ix!=r:
            for k in range(j,nc):
                t=M[r,k];M[r,k]=M[ix,k];M[ix,k]=t
        v=M[r,j]%p
        inv=1
        while (inv*v)%p!=1:inv+=1
        for k in range(j,nc):M[r,k]=(M[r,k]*inv)%p
        for i in range(r+1,nr):
            factor=M[i,j]%p
            if factor:
                for k in range(j+1,nc):M[i,k]=(M[i,k]-factor*M[r,k])%p
                M[i,j]=0
        r+=1
    return r

def factors(n,t,seed,p=101):
    rng=random.Random(seed)
    a=n+1;b=2+n*t;h=(n-1)*t+1;c=n*h;r=a*h
    xs=np.array([[rng.randrange(1,p) for _ in range(a)] for _ in range(r)],dtype=np.int32)
    ys=np.array([[rng.randrange(1,p) for _ in range(b)] for _ in range(r)],dtype=np.int32)
    zs=np.zeros((r,c),dtype=np.int32)
    for group in range(h):
        for i in range(a):
            if i<n:zs[group*a+i,group*n+i]=1
            else:zs[group*a+i,group*n:group*n+n]=1
    return xs,ys,zs

def tangent(n,t,seed=20261202,p=101):
    a=n+1;b=2+n*t;h=(n-1)*t+1;c=n*h;r=a*h
    xs,ys,zs=factors(n,t,seed,p)
    cols=r*(a+b+c)
    rows=a*b*c
    mat=np.zeros((rows,cols),dtype=np.int64)
    for term in range(r):
        off=term*(a+b+c)
        x=xs[term];y=ys[term];z=zs[term]
        for k in np.flatnonzero(z):
            for j in range(b):
                mat[(np.arange(a)*b+j)*c+k,off+np.arange(a)]=(y[j]*z[k])%p
            for i in range(a):
                mat[(i*b+np.arange(b))*c+k,off+a+np.arange(b)]=(x[i]*z[k])%p
        for i in range(a):
            for j in range(b):
                mat[(i*b+j)*c+np.arange(c),off+a+b+np.arange(c)]=(x[i]*y[j])%p
    return mat

def check(n,t,p=101,max_attempts=5):
    a=n+1;b=2+n*t;h=(n-1)*t+1;c=n*h;r=a*h
    D=a+b+c-2;N=a*b*c
    assert 3<=a<=b<=c<=(a-1)*(b-1)
    assert r*D-N==r and 0<r<D
    assert (N+D-1)//D==r
    attempts=[]
    tic=time.perf_counter()
    for attempt in range(max_attempts):
        seed=20261202+17*attempt
        M=tangent(n,t,seed,p)
        rank=rank_exact(M,p)
        attempts.append((seed,rank))
        if rank==N:break
    return {'n':n,'t':t,'shape':[a,b,c],'r':r,'rows':N,'columns':r*(a+b+c),'rank':rank,'full':rank==N,'attempts':attempts,'elapsed_sec':round(time.perf_counter()-tic,3)}

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--max-n',type=int,default=5);parser.add_argument('--max-t',type=int,default=2);args=parser.parse_args()
    for n in range(3,args.max_n+1):
        for t in range(1,args.max_t+1):
            out=check(n,t)
            print(json.dumps(out),flush=True)
            assert out['full']
    print('SHIFTED_RECTANGULAR_GLOBAL_GF101_REGRESSIONS_PASSED',flush=True)
