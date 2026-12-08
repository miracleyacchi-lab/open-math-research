"""Exact finite-field checks of cyclic Fourier one-sided arm construction.
Tests do not substitute for the general proof. Python 3 + NumPy.
"""
import numpy as np
from math import gcd
from random import Random

def prime(x):
    return x>=2 and all(x%d for d in range(2,int(x**.5)+1))
def root(p):
    P=next(P for P in range(1000,100000) if (P-1)%p==0 and prime(P))
    w=next(w for w in range(2,P) if pow(w,p,P)==1 and all(pow(w,d,P)!=1 for d in range(1,p)))
    return P,w

def rank(M,P):
    M=np.array(M,dtype=np.int64).copy()%P; r=0
    for j in range(M.shape[1]):
        if r==M.shape[0]: break
        ix=np.flatnonzero(M[r:,j]);
        if not len(ix): continue
        i=r+int(ix[0]); M[[r,i]]=M[[i,r]]
        M[r,j:]=M[r,j:]*pow(int(M[r,j]),-1,P)%P
        M[r+1:,j:]=(M[r+1:,j:]-M[r+1:,j,None]*M[r,j:])%P
        r+=1
    return r

def instance(n,p,q,u,s,seed=0,direct=True):
    assert 1<=u<=n<=p and 0<=s<=p*q
    P,w=root(p); rng=Random(seed)
    m=[((l+1)*s)//p-(l*s)//p for l in range(p)]
    modes=[l for l in range(p) for _ in range(m[l])]
    W=np.array([[pow(e+1,k,P) for k in range(u)] for e in range(n)],dtype=np.int64)
    Z=np.array([[rng.randrange(P) for _ in range(q)] for _ in modes],dtype=np.int64).reshape(s,q)
    # Fourier block equations, unknowns per mode h are u*q.
    ranks=[]; totals=[]
    for h in range(p):
        rows=[np.outer(W[(h-l)%p],Z[i]).ravel() for i,l in enumerate(modes) if (h-l)%p<n]
        N=len(rows); totals.append(N)
        R=rank(np.array(rows).reshape(N,u*q),P); ranks.append(R)
        assert R<=min(N,u*q)
    assert sum(totals)==n*s
    assert all(t in (n*s//p,(n*s+p-1)//p) for t in totals)
    # Verify independent per-mode witnesses, not merely random controls.
    for h,N in enumerate(totals):
        ids=[(i,(h-l)%p) for i,l in enumerate(modes) if (h-l)%p<n]
        ids.sort(key=lambda z:z[1]); T=min(N,u*q)
        rows=[]
        for t,(i,e) in enumerate(ids[:T]):
            z=np.eye(q,dtype=np.int64)[t%q]
            rows.append(np.outer(W[e],z).ravel())
        assert rank(np.array(rows).reshape(T,u*q),P)==T
    if direct:
        # Direct original tensor arm matrix: W_j=diag(w^(ej))*W.
        # R_j basis in its annihilator via first u pivot coordinates.
        R=[]
        import itertools
        # Solve small systems using Lagrange weights for Vandermonde first u rows.
        for j in range(p):
            for e in range(u,n):
                x=np.zeros(n,dtype=np.int64); x[e]=1
                for t in range(u):
                    a=1
                    for v in range(u):
                        if v!=t: a=a*(e-v)*pow((t-v)%P,-1,P)%P
                    x[t]=-a*pow(w,((e-t)*j)%p,P)%P
                assert all(sum(int(x[t])*pow(w,t*j,P)*int(W[t,k]) for t in range(n))%P==0 for k in range(u))
                for z in range(q):
                    row=np.zeros((n,p,q),dtype=np.int64); row[:,j,z]=x; R.append(row.ravel())
        for i,l in enumerate(modes):
            y=np.array([pow(w,l*j,P) for j in range(p)],dtype=np.int64)
            for e in range(n):
                row=np.zeros((n,p,q),dtype=np.int64); row[e]=np.outer(y,Z[i]); R.append(row.ravel())
        directrank=rank(np.array(R).reshape(len(R),n*p*q),P)
        assert directrank==(n-u)*p*q+sum(ranks),(n,p,q,u,s,P,directrank,ranks)
    return sum(ranks)==min(upq:=u*p*q,n*s)

if __name__=='__main__':
    direct=0; allcases=0; failed=[]; nondiv=0
    for n in range(2,9):
        for p in range(n,n+5):
            for u in range(1,n):
                for q in (1,2,3,5):
                    s=(u*p*q+n-1)//n
                    for v in sorted(set([max(0,s-1),s,min(p*q,s+1)])):
                        d=(n<=5 and p<=7 and q<=3)
                        ok=instance(n,p,q,u,v,0,direct=d)
                        if not ok:
                            failed.append((n,p,q,u,v))
                            assert instance(n,p,q,u,v,1,direct=d)
                        allcases+=1;direct+=d;nondiv+=(u*p%n!=0)
    print('mode witness cases',allcases,'nondivisible',nondiv,'direct original rank checks',direct,'seed0 deficiencies',failed)
