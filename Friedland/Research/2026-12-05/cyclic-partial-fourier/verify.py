"""Exact modular ranks for shared-root cyclic two-evaluation maps.
No floating point. A nonzero modular minor certifies characteristic-zero rank.
"""
import numpy as np
from random import Random
from math import gcd
from collections import Counter

try:
    from numba import njit
except ImportError:
    def njit(f): return f

@njit
def rank(A,p):
    A=A.copy(); m,n=A.shape; r=0
    for j in range(n):
        i=r
        while i<m and A[i,j]==0: i+=1
        if i==m: continue
        for z in range(j,n): A[r,z],A[i,z]=A[i,z],A[r,z]
        # Eliminate by cross multiplication; no inversion required.
        v=A[r,j]
        for i in range(r+1,m):
            u=A[i,j]
            if u:
                for z in range(j+1,n): A[i,z]=(v*A[i,z]-u*A[r,z])%p
                A[i,j]=0
        r+=1
        if r==m: break
    return r

def matrix(k,w,l,s,p,rng):
    roots=rng.sample(range(1,p),k)
    L=np.array([[rng.randrange(p) for _ in range(l)] for _ in range(k)],dtype=np.int64)
    A=np.empty((2*k,l*w),dtype=np.int64)
    for i,t in enumerate(roots):
        v=np.array([pow(t,j,p) for j in range(w)],dtype=np.int64)
        A[2*i]=(L[i,:,None]*v).ravel()%p
        A[2*i+1]=(L[(i+s)%k,:,None]*v).ravel()%p
    return A

def target(k,w,l,s):
    return min(2*k,w*l)-int((k,w,l,s)==(4,3,3,2))

def audit():
    for p in [10007,10009]:
        rng=Random(20261205+p); count=0; retries=0; nondiv=0; exception=0
        for k in range(2,19):
            for w in range(2,k+1):
                for l in range(1,k+1):
                    # All cycle types: s=gcd(k,s); each type is relabeling-equivalent.
                    for s in range(1,k):
                        if gcd(k,s)!=s: continue
                        want=target(k,w,l,s)
                        A=matrix(k,w,l,s,p,rng)
                        got=rank(A,p)
                        if got!=want:
                            print('RETRY',p,k,w,l,s,got,want,flush=True)
                            retries+=1
                            A=matrix(k,w,l,s,p,rng);got=rank(A,p)
                        assert got==want,(p,k,w,l,s,got,want)
                        if k<=8: assert rank(A.T.copy(),p)==got
                        count+=1;nondiv+=bool(2*k%w);exception+=(k,w,l,s)==(4,3,3,2)
        print('PASS',p,'cases',count,'nondivisible',nondiv,'exception',exception,'retries',retries,flush=True)
if __name__=='__main__': audit()
