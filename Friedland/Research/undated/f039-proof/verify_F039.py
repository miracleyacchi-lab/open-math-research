#!/usr/bin/env python3
"""Exact regression tests for rounded Euclidean packing and genuine mixed equations.
No floating point arithmetic. This code does not replace the symbolic proof.
"""
from math import ceil
from collections import Counter
import numpy as np
from numba import njit

def F(d,n):
    k,s=divmod(d,n)
    return k+(F(n,s) if s else 0)

def packing(d,n,p,q,upper):
    assert d>=n>=1 and 1<=p<=q
    assert (d*p<=n*q) if upper else (d*p>=n*q)
    k,s=divmod(d,n)
    if upper and q>=p*(k+bool(s)):
        W=[n]*k+([s] if s else [])
        G=[[i] for i in range(len(W)) for _ in range(p)]+[[] for _ in range(q-p*len(W))]
    elif not upper and q<=k*p:
        W=[n]*k+([s] if s else [])
        G=[[] for _ in range(q)]
        for i in range(k):
            for j in range(p):G[(i*p+j)%q].append(i)
        if s:
            for j in range(p):G[j].append(k)
    else:
        assert s
        q0=q-(k-1)*p;t=q0-p
        assert t>=1
        W0,G0=packing(n+s,s,t,q0,not upper)
        W=[n]*(k-1)+W0
        G=[[i] for i in range(k-1) for _ in range(p)]
        G += [[k-1+i for i in range(len(W0)) if i not in set(g)] for g in G0]
    assert sum(W)==d and all(1<=w<=n for w in W) and len(W)<=F(d,n)
    assert len(G)==q
    C=Counter(i for g in G for i in g)
    assert all(C[i]==p for i in range(len(W)))
    for g in G:
        assert len(set(g))==len(g)
        weight=sum(W[i] for i in g)
        assert (weight<=n if upper else weight>=n)
    return W,G

@njit
def rank(A,P,inv):
    A=A.copy();m,n=A.shape;r=0
    for j in range(n):
        if r==m: break
        s=r
        while s<m and A[s,j]==0:s+=1
        if s==m:continue
        if s!=r:
            for k in range(j,n):A[r,k],A[s,k]=A[s,k],A[r,k]
        u=inv[A[r,j]]
        for k in range(j,n):A[r,k]=A[r,k]*u%P
        for i in range(r+1,m):
            u=A[i,j]
            if u:
                for k in range(j,n):A[i,k]=(A[i,k]-u*A[r,k])%P
        r+=1
    return r

def poly_mul_linear(poly,x,P):
    out=[0]*(len(poly)+1)
    for j,v in enumerate(poly):
        out[j]=(out[j]-x*v)%P;out[j+1]=(out[j+1]+v)%P
    return out

def mixed_matrix(a,n,d,p,q,P):
    m=a*n-d
    upper=d*p<=n*q
    if q<p:
        W=[n]+[0]*(a-1)
        left=d-n
        for i in range(1,a):
            W[i]=min(n,left);left-=W[i]
        assert left==0
        G=None
    else:
        W,G=packing(d,n,p,q,upper)
        assert len(W)<=a
        W+= [0]*(a-len(W))
    rows=[];nodes=[];node=1
    for i,w in enumerate(W):
        poly=[1];lam=list(range(node,node+w));node+=w;nodes+=lam
        for x in lam:poly=poly_mul_linear(poly,x,P)
        for s in range(n-w):
            z=[0]*s+poly+[0]*(n-s-len(poly))
            for j in range(p):
                row=np.zeros((p,a,n),dtype=np.int64);row[j,i,:]=z
                rows.append(row.ravel())
    assert len(rows)==m*p
    for l in range(q):
        if q<p:
            x=np.zeros(a,dtype=np.int64);x[0]=1
            y=np.zeros(p,dtype=np.int64);y[l]=1
        else:
            x=np.zeros(a,dtype=np.int64);x[G[l]]=1
            y=np.array([pow(l+1,j,P) for j in range(p)],dtype=np.int64)
        for k in range(n):
            row=np.zeros((p,a,n),dtype=np.int64);row[:,:,k]=(y[:,None]*x[None,:])%P
            rows.append(row.ravel())
    return np.array(rows,dtype=np.int64).reshape(m*p+n*q,a*n*p)

def check_mixed():
    cases=[]
    for a,n,d in [(4,3,6),(5,4,7),(5,4,8),(6,5,10),(8,7,14),(7,5,12),(6,4,10),(5,6,10),(6,6,12),(8,5,21)]:
        if F(d,n)>a:continue
        for p in [1,2,3,5,7]:
            for q in sorted({d*p//n,(d*p+n-1)//n,max(0,p-1)}):
                if q<1:continue
                cases.append((a,n,d,p,q))
    for P in [1009,1013]:
        inv=np.array([0]+[pow(i,-1,P) for i in range(1,P)],dtype=np.int64)
        for a,n,d,p,q in cases:
            M=mixed_matrix(a,n,d,p,q,P)
            rr=rank(M,P,inv)
            assert rr==min(M.shape),(a,n,d,p,q,P,rr,M.shape)
        print('MIXED_MATRIX_FULL_PROFILE',P,len(cases),flush=True)

def check_global_arithmetic():
    count=0; nonintegral=0
    for n in range(3,41):
        for a in range(n+1,(n-1)**2+1):
            for h in [0,1]:
                m=(a-1)*(n-1)+1-h;d=a*n-m;B0=m+h;R0=m+h*a
                assert d*d<=a*n*n and F(d,n)<=a
                for L in [ceil(a/n),ceil(a/n)+1,ceil(a/n)+8]:
                    b=n*L;s=a+b-2;c=m*s//d;r=m*L
                    assert a<=b<=c<=(a-1)*(b-1) and c>=B0
                    assert (a*b*c+s+c-1)//(s+c)==r
                    assert R0+(d*(c-B0)+n-1)//n<=r
                    count+=1;nonintegral+=bool(m*s%d)
    print('GLOBAL_ROUNDED_ARITHMETIC',count,'NONINTEGRAL_ENDPOINTS',nonintegral,flush=True)

def check_packing():
    count=0
    for n in range(1,26):
        for d in range(n,4*n+1):
            for p in range(1,13):
                for upper in (False,True):
                    q=(d*p+n-1)//n if upper else d*p//n
                    packing(d,n,p,q,upper);count+=1
                    # Test non-optimal group counts, too.
                    q=q+1 if upper else max(p,q-1)
                    packing(d,n,p,q,upper);count+=1
    print('ROUNDED_PACKING_EXACT',count,flush=True)

if __name__=='__main__':
    check_packing();check_mixed();check_global_arithmetic()
    print('ALL_FINITE_REGRESSIONS_PASS; UNIVERSAL_STATEMENT_REQUIRES_PROOF')
