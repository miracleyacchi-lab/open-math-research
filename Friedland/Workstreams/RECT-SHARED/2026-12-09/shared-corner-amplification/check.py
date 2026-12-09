"""Exact finite-field certificates for common-row/common-column amplification.
Run: python -u check.py [--direct]
Each chosen integer tuple is used unchanged modulo both primes; no reseeding.
"""
import sys
import numpy as np

PRIMES=(1009,1013)
# (a,p,q,e,d,n); one shared point; b=gp+e, c=gq+d, r=gn+1.
CASES=[(3,10,15,1,1,18),(3,12,15,1,1,20),
       (4,3,6,1,1,8),(4,6,10,1,1,15),(4,6,12,1,1,16),
       (4,10,15,1,1,24),(4,9,18,1,1,24),
       (5,4,12,1,1,15),(5,4,12,1,2,15),(5,6,12,1,2,20),
       (5,6,14,1,2,21),(5,8,12,2,1,24),
       (6,5,10,2,1,20),(6,6,12,2,1,24),(6,5,20,1,1,24),
       (7,6,15,2,1,30)]

def rank_mod(M,p):
    A=np.array(M,dtype=np.int64)%p
    k=0
    for j in range(A.shape[1]):
        piv=np.flatnonzero(A[k:,j])
        if not len(piv):continue
        i=k+int(piv[0]); A[[k,i]]=A[[i,k]]
        A[k]=(A[k]*pow(int(A[k,j]),-1,p))%p
        A[k+1:]=(A[k+1:]-A[k+1:,j,None]*A[k])%p
        k+=1
        if k==A.shape[0]:break
    return k

def tensor(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
def eye(k):return np.eye(k,dtype=np.int64)

def tangent(X,Y,Z):
    a,b,c=X.shape[1],Y.shape[1],Z.shape[1]
    cols=[]
    for x,y,z in zip(X,Y,Z):
        cols.extend(tensor(u,y,z) for u in eye(a))
        cols.extend(tensor(x,v,z) for v in eye(b))
        cols.extend(tensor(x,y,w) for w in eye(c))
    return np.stack(cols,axis=1)

def rand(rng,*dims):return rng.integers(0,1009,dims,dtype=np.int64)

def seed(a,p,q,e,d,n):return 20261209+1000000*a+10000*p+100*q+10*e+d

def local(case):
    a,p,q,e,d,n=case;rng=np.random.default_rng(seed(*case))
    X=rand(rng,n+1,a);Y=rand(rng,n+1,p+e);Z=rand(rng,n+1,q+d)
    # First label is the shared point; fix it to coordinate basis vectors.
    X[0]=eye(a)[0];Y[0]=eye(p+e)[0];Z[0]=eye(q+d)[0]
    M=tangent(X,Y,Z)
    X1=rand(rng,n,a);Y1=rand(rng,n,p);X2=rand(rng,n,a);Z2=rand(rng,n,q)
    cols=[]
    for x,y in zip(X1,Y1):cols.extend(tensor(x,y,w) for w in eye(q))
    for x,z in zip(X2,Z2):cols.extend(tensor(x,v,z) for v in eye(p))
    N=np.stack(cols,axis=1)
    return M,N

def arithmetic(case):
    a,p,q,e,d,n=case
    K=a*(p*p*d+q*q*e-p*q*(a-2))
    assert n*(p+q)==a*p*q
    assert 0<=K<(p+q)**2
    assert K+a*e*d*(p+q)<=(p+q)*(p+q+e+d+a-2)
    for g in [1,2,3,10,100,1000000]:
        b=g*p+e;c=g*q+d;r=g*n+1
        D=a+b+c-2
        assert (r-1)*D<a*b*c<=r*D

def direct(case,g):
    a,p,q,e,d,n=case;b=g*p+e;c=g*q+d;r=g*n+1
    rng=np.random.default_rng(seed(*case)+g*203)
    X=rand(rng,r,a);Y=np.zeros((r,b),dtype=np.int64);Z=np.zeros((r,c),dtype=np.int64)
    X[0]=eye(a)[0];Y[0,0]=Z[0,0]=1
    for j in range(g):
        I=slice(1+j*n,1+(j+1)*n)
        Y[I,:e]=rand(rng,n,e);Y[I,e+j*p:e+(j+1)*p]=rand(rng,n,p)
        Z[I,:d]=rand(rng,n,d);Z[I,d+j*q:d+(j+1)*q]=rand(rng,n,q)
    M=tangent(X,Y,Z)
    ranks=tuple(rank_mod(M,z) for z in PRIMES)
    print('direct',case,'g',g,'shape',M.shape,'ranks',ranks,flush=True)
    return max(ranks)==a*b*c

if __name__=='__main__':
    good=[]
    for case in CASES:
        arithmetic(case)
        M,N=local(case)
        A=tuple(rank_mod(M,z) for z in PRIMES);B=tuple(rank_mod(N,z) for z in PRIMES)
        ok=max(A)==M.shape[0] and max(B)==N.shape[0]
        print('seed',case,'diag',M.shape,A,'cross',N.shape,B,'PASS' if ok else 'FAIL',flush=True)
        if ok:good.append(case)
    print('success',len(good),'/',len(CASES),flush=True)
    print('successful seeds',good,flush=True)
    if '--direct' in sys.argv:
        small=[c for c in good if c[0]*c[1]*c[2]<=250]
        print('direct passed',sum(direct(c,2) for c in small),'/',len(small),flush=True)
