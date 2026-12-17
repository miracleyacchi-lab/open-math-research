#!/usr/bin/env python3
"""Exact finite checks for the local homogeneous primitive map and endpoint scalar.
These are algebraic regressions, not a proof of the geometric lifting argument.
"""
from itertools import product, combinations
from collections import defaultdict
from math import factorial
from random import Random


def compositions(d,m):
    if d==1:
        yield (m,); return
    for a in range(m+1):
        for tail in compositions(d-1,m-a): yield (a,)+tail


def local_check(d,m,p):
    E=list(compositions(d,m)); idx={e:i for i,e in enumerate(E)}
    parent=list(range(len(E))); killed=set(); relations=0
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]]; i=parent[i]
        return i
    def union(i,j): parent[root(i)]=root(j)
    fac=[factorial(i)%p for i in range(m+1)]
    def L(e):
        a=1
        for x in e:a=a*fac[x]%p
        return a
    if m:
        for b in compositions(d,m-1):
            for i,j in combinations(range(d),2):
                e=list(b);e[j]+=1;e=tuple(e)
                f=list(b);f[i]+=1;f=tuple(f)
                a=(b[i]+1)%p;c=(b[j]+1)%p
                assert (a*L(e)-c*L(f))%p==0
                if a and c: union(idx[e],idx[f])
                elif a:killed.add(idx[e])
                elif c:killed.add(idx[f])
                relations+=1
    dead={root(i) for i in killed}
    live={root(i) for i in range(len(E))}-dead
    assert len(live)==1,(d,m,p,len(live))
    assert any(L(e) for e in E)
    assert all((root(idx[e]) not in dead)==bool(L(e)) for e in E)
    # A connected component gives at most one dimension; lambda gives one.
    return relations


def rank(A,p):
    A=[list(x) for x in A];r=0
    for j in range(len(A[0])):
        k=next((i for i in range(r,len(A)) if A[i][j]%p),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r];u=pow(A[r][j]%p,-1,p);A[r]=[u*x%p for x in A[r]]
        for i in range(r+1,len(A)):
            c=A[i][j]%p
            if c:A[i]=[(a-c*b)%p for a,b in zip(A[i],A[r])]
        r+=1
        if r==len(A):break
    return r


def lambda_m(B,m,p):
    # multiply truncated geometric series of (1+row_a dot z)^(-1)
    d=len(B);zero=(0,)*d; P={zero:1}
    # Ordinary degrees <=m. All arithmetic mod p.
    for row in B:
        out=P.copy(); term=P.copy()
        for k in range(1,m+1):
            q=defaultdict(int)
            for e,v in term.items():
                if sum(e)==m:continue
                for j,a in enumerate(row):
                    if a:q[e[:j]+(e[j]+1,)+e[j+1:]]-=a*v
            term={e:v%p for e,v in q.items() if v%p}
            if not term:break
            for e,v in term.items():out[e]=(out.get(e,0)+v)%p
        P={e:v for e,v in out.items() if v}
    fac=[factorial(i)%p for i in range(m+1)];ans=0
    for e,v in P.items():
        if sum(e)!=m:continue
        for a in e:v=v*fac[a]%p
        ans=(ans+v)%p
    return ans


def normalized(V,i,p):
    J=[j for j in range(len(V)) if j!=i]
    return [[V[k][a]*pow(V[k][i]*V[i][a]%p,-1,p)%p for k in J] for a in J]


def main():
    cnt=rel=0
    for p in (3,5,7,11):
        for d in range(2,9):
            for m in range(d-1):
                rel+=local_check(d,m,p);cnt+=1
    print('local primitive quotient',cnt,'cases,',rel,'relations PASS',flush=True)
    rng=Random(20261217);cnt=0
    for p in (5,7,11):
        for d,m in ((3,1),(4,2),(5,3),(6,4)):
            for _ in range(6):
                B=[[rng.randrange(p) for j in range(d)] for i in range(d)]
                a=lambda_m(B,m,p)
                assert a==lambda_m(list(zip(*B)),m,p)
                assert lambda_m([[-x%p for x in r] for r in B],m,p)==(-1)**m*a%p
                cnt+=1
    print('lambda transpose and homogeneity',cnt,'PASS',flush=True)
    cnt=0
    for n,p in ((6,7),(8,11)):
        for _ in range(3):
            while True:
                V=[[0]*n for _ in range(n)]
                for i,j in combinations(range(n),2):
                    V[i][j]=rng.randrange(1,p);V[j][i]=-V[i][j]%p
                if rank(V,p)==n:break
            for i in range(n):
                B=normalized(V,i,p)
                assert all((B[a][b]+B[b][a])%p==0 for a in range(n-1) for b in range(n-1))
                assert lambda_m(B,n-3,p)==0
                cnt+=1
    print('normalized skew endpoint scalar',cnt,'PASS',flush=True)
    # Explicit example showing that the sufficient condition is not automatic.
    # All off-diagonal entries nonzero and all endpoint scalars nonzero.
    for _ in range(200):
        n=6;p=7;V=[[0 if i==j else rng.randrange(1,p) for j in range(n)] for i in range(n)]
        if rank(V,p)!=n:continue
        vals=[lambda_m(normalized(V,i,p),n-3,p) for i in range(n)]
        if all(vals):
            print('nonautomatic example n=6 p=7',V,'scalars',vals,'PASS',flush=True);break
    else:raise AssertionError('example not found')

if __name__=='__main__': main()
