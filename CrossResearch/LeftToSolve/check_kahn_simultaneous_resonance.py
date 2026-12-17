#!/usr/bin/env python3
"""Exact regression for simultaneous circuit-point corrections; not a proof of geometry."""
from itertools import product, combinations
from math import factorial
from collections import defaultdict
from random import Random
import hashlib

def rank(A,p):
    A=[list(x) for x in A];r=0
    if not A:return 0
    for j in range(len(A[0])):
        k=next((i for i in range(r,len(A)) if A[i][j]%p),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r];u=pow(A[r][j]%p,-1,p);A[r]=[u*x%p for x in A[r]]
        for i in range(r+1,len(A)):
            c=A[i][j]%p
            if c:A[i]=[(x-c*y)%p for x,y in zip(A[i],A[r])]
        r+=1
        if r==len(A):break
    return r

def times(f,l,m,p):
    out=defaultdict(int)
    for e,v in f.items():
        if sum(e)>=m:continue
        for j,a in enumerate(l):
            if a:out[e[:j]+(e[j]+1,)+e[j+1:]]+=a*v
    return {e:v%p for e,v in out.items() if v%p}

def geom(f,l,m,p):
    out=defaultdict(int,f);term=f
    for _ in range(m):
        term=times(term,[-a for a in l],m,p)
        if not term:break
        for e,v in term.items():out[e]+=v
    return {e:v%p for e,v in out.items() if v%p}

def lam(f,m,p):
    fs=[factorial(i)%p for i in range(m+1)];ans=0
    for e,v in f.items():
        if sum(e)!=m:continue
        for a in e:v=v*fs[a]%p
        ans=(ans+v)%p
    return ans

def shifted(f,l,deg,p):
    return (lam(f,deg,p)+lam(times(f,l,deg,p),deg,p))%p

def norm(V,j,p):
    J=[i for i in range(len(V)) if i!=j]
    B=[[V[k][a]*pow(V[k][j]*V[j][a]%p,-1,p)%p for k in J] for a in J]
    return J,B

def local(V,j,p):
    n=len(V);d=n-1;m=d-2;J,B=norm(V,j,p);idx={i:k for k,i in enumerate(J)}
    P={(0,)*d:1}
    for row in B:P=geom(P,row,d,p)
    sigma=lam(P,m,p);R={};D={};old={}
    # normalized scalars: common denominator ell^3, divide Lambda_d by 2.
    for a in J:
        k=idx[a]
        R[a,j]=V[j][a]*shifted(P,B[k],m+1,p)%p
        D[j,a]=V[j][a]*shifted(P,B[k],m+2,p)*pow(2,-1,p)%p
    for b in J:
        l=idx[b];G1=geom({e:c for e,c in P.items() if sum(e)<=m},B[l],m,p)
        G2=geom(G1,B[l],m,p)
        G2z=times(G2,[int(k==l) for k in range(d)],m,p)
        for a in J:
            if a==b:continue
            k=idx[a]
            val=shifted(G1,B[k],m,p)
            old[a,b]=val
            R[a,b]=val*V[j][a]*pow(V[j][b],-1,p)%p
            D[b,a]=shifted(G2z,B[k],m,p)*V[j][a]*pow(V[b][j]*V[j][b]**2%p,-1,p)%p
        R[j,b]=0;D[b,j]=0
    # independently verify normalization for the original form: ell^2 G.
    P0={e:c for e,c in P.items() if sum(e)==m}
    assert lam(times(times(P0,[1]*d,d,p),[1]*d,d,p),d,p)==2*sigma%p
    return sigma,R,D,old

def calc(V,p):
    n=len(V);ids=[(a,b) for a,b in product(range(n),repeat=2) if a!=b]
    data=[local(V,j,p) for j in range(n)]; sig=[v[0] for v in data]
    R=[[v[1][a,b] for a,b in ids] for v in data]
    D=[[v[2][a,b] for a,b in ids] for v in data]
    A=[r+d for r,d in zip(R,D)]
    old=any(v[0]==0 or any(v[3].values()) for v in data)
    r1=rank(R,p);r2=rank(A,p)
    aug1=rank([r+[s] for r,s in zip(R,sig)],p)
    aug2=rank([r+[s] for r,s in zip(A,sig)],p)
    return sig,old,r1,aug1,r2,aug2

def flat_checks(V,p):
    n=len(V);ct=0
    # All subsets of the two bases (including nonclosed sets); when r=s+2,
    # a positive M and a double pole require rank 1 and S contained in J,
    # apart from the independent s=1 arrangement (not an irreducible flat).
    for s in range(1,n):
        for S in combinations(range(n),s):
            for c in range(max(0,s-1),min(n-1,s+2)+1):
                for J in combinations(range(n),c):
                    Jc=[j for j in range(n) if j not in J]
                    r=c+rank([[V[k][a] for a in S] for k in Jc],p)
                    if r>=n:continue
                    M=2*(c-s);b0=r-s
                    if b0==0:assert M<=-2
                    if b0==1:assert M<=0
                    if b0==2 and M>0:assert (s==1 and c==2) or (c==s+1 and set(S)<=set(J))
                    ct+=1
    return ct

def main():
    rng=Random(20261218)
    for n,p in ((5,5),(6,7),(8,11)):
        V=[[int(i!=j) for j in range(n)] for i in range(n)]
        assert rank(V,p)==n
        print('J-I',n,p,calc(V,p),flush=True)
    counts=[0,0,0,0];flats=0
    for n,p,N in ((5,5,20),(6,7,20),(8,11,4)):
        for _ in range(N):
            while True:
                V=[[0 if a==b else rng.randrange(1,p) for b in range(n)] for a in range(n)]
                if rank(V,p)==n:break
            sig,old,r1,a1,r2,a2=calc(V,p)
            counts[0]+=1;counts[1]+=old;counts[2]+=(r1==a1);counts[3]+=(r2==a2)
            if _==0:flats+=flat_checks(V,p)
        print('running counts',n,p,counts,'flat cases',flats,flush=True)
    print('FINAL',counts,'flat cases',flats,flush=True)
if __name__=='__main__':main()
