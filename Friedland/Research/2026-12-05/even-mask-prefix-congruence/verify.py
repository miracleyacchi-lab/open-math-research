from collections import Counter
from math import isqrt
from random import Random
import numpy as np
from prefix import feasible, allowed

def starts(k):
    if k==4:return [0,3,0,3]
    m=k//2
    P=[(2*s+(s>=m))%k for s in range(k)]
    P[m-1]=0;P[m]=k-1
    return P

def edges(k):
    return [(p,(s-p-1)%k+k,s) for s,P in enumerate(starts(k)) for p in (P,(P+1)%k)]

def comps(k,edges):
    par=list(range(2*k))
    def find(x):
        while par[x]!=x: x=par[x]
        return x
    for a,b,s in edges:par[find(a)]=find(b)
    C=Counter(find(i) for i in range(2*k)); B=Counter()
    for i in range(2*k):B[find(i)]+=1 if i<k else -1
    return len(C),sorted(B.values())

def rank(A,p):
    A=np.array(A,dtype=np.int64).copy()%p;m,n=A.shape;r=0
    for j in range(n):
        if r==m:break
        nz=np.flatnonzero(A[r:,j])
        if not len(nz):continue
        i=r+int(nz[0]);A[[r,i]]=A[[i,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j:j+1]*A[r:r+1,j:])%p;r+=1
    return r

def field(k,base):
    p=1+((base+k-1)//k)*k
    while any(p%d==0 for d in range(2,isqrt(p)+1)):p+=k
    z=next(t for t in range(2,p) if pow(t,k,p)==1 and len({pow(t,i,p) for i in range(k)})==k)
    return p,z

def actual(k,p,z):
    w=k-1;P=starts(k)
    C={((P[s]+i)%k,(s-P[s]-i)%k) for s in range(k) for i in range(3)}
    probes=sorted(set((a,b) for a in range(k) for b in range(k))-C)
    cells=[(i,j) for i in range(k) for j in range(k) if i!=j]
    D=k*(k-1)*(w-2);M=np.zeros((len(probes)*w,D),np.int64)
    assert M.shape==(D,D)
    for j,(i,h) in enumerate(cells):
        u,v=pow(z,i,p),pow(z,h,p);f=np.array([u*v,-u-v,1],np.int64)%p
        for n,(a,b) in enumerate(probes):
            coef=pow(z,-a*i-b*h,p)
            for l in range(w-2):M[n*w+l:n*w+l+3,j*(w-2)+l]=coef*f%p
    return rank(M,p),rank(M.T,p),D

def brute(n,r,s,m0):
    states={(0,0)}
    for m in range(m0+1,r+1):
        nxt={(0,0)}
        for D,mu in states:
            for v in range(mu+1,s):
                if any((m*e-D-v)%n==0 for e in range(v,s)):nxt.add((D+v,v))
        states=nxt
    return {D for D,mu in states if D}

def main():
    count=0
    for k in range(4,202,2):
        E=edges(k);assert len(E)==2*k
        for missing in range(k):
            h,b=comps(k,[e for e in E if e[2]!=missing]);assert h==2 and b[0]!=0 and b[0]==-b[1],(k,missing,h,b)
            count+=1
    print('PASS even construction',99,'widths',count,'deletion graphs')
    for k in (4,6,8,10):
        for base in (1000,2000):
            p,z=field(k,base);r,rt,D=actual(k,p,z);assert r==rt==D
            print('PASS actual character coefficient matrix',k,k-1,p,D)
    rng=Random(20261205)
    for _ in range(3000):
        n=rng.randrange(2,22);r=n+rng.randrange(1,16);s=rng.randrange(2,18);m0=rng.randrange(n,r+1)
        assert feasible(n,r,s,m0)==brute(n,r,s,m0)
        m=rng.randrange(n,r+1);D=rng.randrange(200);v=rng.randrange(s)
        assert allowed(m,n,s,D,v)==any((m*e-D)%n==0 for e in range(v,s))
    print('PASS prefix bitset vs independent direct recurrence',3000,'and residue tests',3000)
if __name__=='__main__':main()
