#!/usr/bin/env python3
"""Friedland F028: entirely deterministic GF(p) finite tangent-rank audit.

For (n,t,s) this builds all factor triples, the ORIGINAL tangent matrix,
and exact modular Gaussian row elimination. It does NOT prove full rank for
all n,t,s; each successful invocation certifies only the chosen finite format.
Needs NumPy and Numba; no precomputed factor lists, randomness, external data,
or floating-point rank approximations.

Example: python friedland_F028_standalone_exact.py 4 1 2 101
"""
import argparse
import json
from time import perf_counter
import numpy as np
from numba import njit

@njit(cache=True)
def full_rank_gfp(matrix, p):
    rows, cols = matrix.shape
    inv = np.zeros(p, dtype=np.int64)
    for d in range(1, p):
        for e in range(1, p):
            if d * e % p == 1:
                inv[d] = e
                break
    r = 0
    for col in range(cols):
        if r == rows:
            break
        pivot = r
        while pivot < rows and matrix[pivot, col] % p == 0:
            pivot += 1
        if pivot == rows:
            continue
        if pivot != r:
            for k in range(col, cols):
                val = matrix[r, k]
                matrix[r, k] = matrix[pivot, k]
                matrix[pivot, k] = val
        x = matrix[r, col] % p
        q = inv[x]
        assert q != 0
        for k in range(col, cols):
            matrix[r, k] = matrix[r, k] * q % p
        for j in range(r+1, rows):
            mul = matrix[j, col] % p
            if mul:
                for k in range(col+1, cols):
                    matrix[j, k] = (matrix[j, k] - mul * matrix[r, k]) % p
                matrix[j, col] = 0
        r += 1
    return r

def factors(n,t,s,p):
    assert n >= 3 and t >= 1 and 2 <= s <= n-1
    a = n+1; b = n*t+s+1; h = (n-1)*t+s-1; c = n*h; q=n-s; r=a*h+q
    D=a+b+c-2
    assert (a,b,c)==tuple(sorted((a,b,c)))
    assert c <= (a-1)*(b-1)
    assert (a*b*c+D-1)//D==r
    assert r*D-a*b*c==q*(t+n+1)
    X=np.zeros((r,a),dtype=np.int64)
    Y=np.zeros((r,b),dtype=np.int64)
    Z=np.zeros((r,c),dtype=np.int64)
    for u in range(r):
        lam=u+1
        for j in range(b):
            Y[u,j]=pow(lam,j,p)
        if u < a*h:
            group,i=divmod(u,a)
            X[u,i]=(X[u,i]+1)%p
            X[u,(i+1)%a]=(X[u,(i+1)%a]+lam)%p
            X[u,(i+2)%a]=(X[u,(i+2)%a]+lam*lam)%p
            if i<n:Z[u,group*n+i]=1
            else:Z[u,group*n:group*n+n]=1
        else:
            v=u-a*h
            X[u]=np.arange(1,a+1)%p
            for k in range(c):Z[u,k]=pow(k+1,v+1,p)
    return X,Y,Z,(a,b,c,r)

def jacobian(X,Y,Z,shape):
    a,b,c,r=shape
    out=np.zeros((a*b*c,r*(a+b+c)),dtype=np.int64)
    for u in range(r):
        off=u*(a+b+c)
        x=X[u];y=Y[u];z=Z[u]
        # Exact derivatives: du_i * y_j*z_k, x_i * dv_j*z_k, x_i*y_j*dw_k
        for k in np.flatnonzero(z):
            for j in range(b):
                out[(np.arange(a)*b+j)*c+k,off+np.arange(a)]=y[j]*z[k]
            for i in range(a):
                out[(i*b+np.arange(b))*c+k,off+a+np.arange(b)]=x[i]*z[k]
        for i in range(a):
            for j in range(b):
                out[(i*b+j)*c+np.arange(c),off+a+b+np.arange(c)]=x[i]*y[j]
    return out

def audit(n,t,s,p):
    ts=perf_counter()
    X,Y,Z,shape=factors(n,t,s,p)
    A=jacobian(X,Y,Z,shape)
    A%=p
    rank=full_rank_gfp(A,p)
    a,b,c,r=shape
    return dict(n=n,t=t,s=s,prime=p,shape=[a,b,c],points=r,
                matrix=[a*b*c,r*(a+b+c)],rank=rank,full=(rank==a*b*c),
                elapsed_seconds=round(perf_counter()-ts,3))

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('n',type=int);parser.add_argument('t',type=int)
    parser.add_argument('s',type=int);parser.add_argument('p',type=int)
    args=parser.parse_args()
    d=audit(args.n,args.t,args.s,args.p)
    print(json.dumps(d,sort_keys=True))
    if not d['full']:
        raise SystemExit('FULL_RANK_NOT_OBTAINED_FOR_THIS_MODULAR_SPECIALIZATION')
    print('F028_ONE_FINITE_EXACT_TANGENT_CERTIFICATE_VERIFIED')
