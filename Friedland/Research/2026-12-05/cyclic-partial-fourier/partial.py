"""Actual partial Fourier packet, after full packets, on marked square.
All arithmetic modulo prime. Shared amplitudes and shared marked roots.
"""
import numpy as np
from random import Random
from math import isqrt
from verify import rank
from numba import njit

@njit
def rref(A,p,inv):
    A=A.copy(); m,n=A.shape; piv=np.empty(min(m,n),np.int64); r=0
    for j in range(n):
        i=r
        while i<m and A[i,j]==0: i+=1
        if i==m: continue
        for z in range(j,n): A[r,z],A[i,z]=A[i,z],A[r,z]
        c=inv[A[r,j]]
        for z in range(j,n): A[r,z]=(A[r,z]*c)%p
        for i in range(m):
            u=A[i,j]
            if i!=r and u:
                for z in range(j+1,n): A[i,z]=(A[i,z]-u*A[r,z])%p
                A[i,j]=0
        piv[r]=j; r+=1
        if r==m: break
    free=np.empty(n-r,np.int64); f=0; i=0
    for j in range(n):
        if i<r and piv[i]==j: i+=1
        else: free[f]=j;f+=1
    K=np.zeros((n,n-r),np.int64)
    for v in range(n-r):
        j=free[v];K[j,v]=1
        for i in range(r): K[piv[i],v]=(-A[i,j])%p
    return K

def prime(x): return x>=2 and all(x%d for d in range(2,isqrt(x)+1))
def setup(k,p0):
    p=((p0-1+k-1)//k)*k+1
    while not prime(p):p+=k
    z=next(pow(i,(p-1)//k,p) for i in range(2,p) if len({pow(pow(i,(p-1)//k,p),j,p) for j in range(k)})==k)
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    return p,z,inv

def system(k,w,p,z,inv,rng):
    m=k*(w-2)//w
    u=rng.sample(range(1,p),k)
    A=np.array([[rng.randrange(p) for i in range(k)] for j in range(m+1)],dtype=np.int64)
    residual=[]
    for s in range(1,k):
        M=np.zeros(((m+1)*w,k*(w-2)),dtype=np.int64)
        for i in range(k):
            v=u[(i-s)%k];f=np.array([u[i]*v,-u[i]-v,1],np.int64)%p
            for d in range(w-2):
                for j in range(m+1): M[j*w+d:j*w+d+3,i*(w-2)+d]=A[j,i]*f%p
        K=rref(M[:m*w],p,inv)
        assert np.all(M[:m*w]@K%p==0)
        residual.append(M[m*w:]@K%p)
    D=sum(M.shape[1] for M in residual)
    full=np.concatenate([np.concatenate([pow(z,d*s,p)*M%p for s,M in enumerate(residual,1)],axis=1) for d in range(k-1)],axis=0)
    if rank(full,p)!=D: return None
    return D,[rank(full[:q*w],p) for q in range(1,k)]

def audit():
    counts=0; defects=[]; retries=0
    for k in range(3,13):
        for p0 in [10000,20000]:
            p,z,inv=setup(k,p0);rng=Random(k*200000+p)
            for w in range(3,k+1):
                if 2*k%w==0:continue
                data=system(k,w,p,z,inv,rng)
                if data is None:
                    retries+=1;data=system(k,w,p,z,inv,rng)
                assert data is not None
                D,rr=data
                for q,R in enumerate(rr,1):
                    want=min(D,q*w)
                    d=k*(w-2)%w
                    ds=[d]*(k-1)
                    if (k,w)==(4,3): ds[1]+=1
                    assert D==sum(ds),(k,w,D,ds)
                    lower=max(sum(sorted(ds,reverse=True)[:q]),D-(k-1-q)*w)
                    assert lower<=R<=want,(k,w,p,q,R,lower,want)
                    if R!=want:
                        defects.append((k,w,q,p,D,R,want));print('DEFECT',defects[-1],flush=True)
                    counts+=1
        print('DONE k',k,'cases',counts,flush=True)
    print('PASS bounds',counts,'defects',len(defects),'retries',retries,flush=True)
if __name__=='__main__':audit()
