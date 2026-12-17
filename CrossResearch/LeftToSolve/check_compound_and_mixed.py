#!/usr/bin/env python3
"""Exact modular regression, not a proof over arbitrary fields."""
from itertools import combinations, product
from collections import defaultdict
from random import Random
from math import comb

def rank(A,p):
    B={}
    for row in A:
        row=[int(x)%p for x in row]
        for j,b in sorted(B.items()):
            a=row[j]
            if a: row=[(x-a*y)%p for x,y in zip(row,b)]
        j=next((j for j,x in enumerate(row) if x),None)
        if j is not None:B[j]=[x*pow(row[j],-1,p)%p for x in row]
    return len(B)

def inverse(A,p):
    n=len(A); B=[list(r)+[int(i==j) for j in range(n)] for i,r in enumerate(A)]
    for j in range(n):
        i=next((i for i in range(j,n) if B[i][j]%p),None)
        if i is None:return None
        B[i],B[j]=B[j],B[i]; u=pow(B[j][j]%p,-1,p); B[j]=[u*x%p for x in B[j]]
        for i in range(n):
            if i!=j:
                u=B[i][j];B[i]=[(x-u*y)%p for x,y in zip(B[i],B[j])]
    return [r[n:] for r in B]

def mul(f,l,p,cap):
    g=defaultdict(int)
    for e,a in f.items():
        for j,b in enumerate(l):
            if b and e[j]<cap:
                t=e[:j]+(e[j]+1,)+e[j+1:];g[t]=(g[t]+a*b)%p
    return {e:a for e,a in g.items() if a}

def poly(A,p,cap):
    n=len(A[0]); f={(0,)*n:1}
    for l in A:f=mul(f,l,p,cap)
    return f

def exps(n,k):
    if n==1:yield (k,);return
    for i in range(k+1):
        for t in exps(n-1,k-i):yield (i,)+t

def compound(A,k,p):
    n=len(A); S=list(combinations(range(n),k)); E=[tuple(int(j in s) for j in range(n)) for s in S]
    return [[f.get(e,0) for e in E] for s in S for f in [poly([A[i] for i in s],p,1)]]

def repeated_block(V,k,p):
    n=len(V); E=[e for e in exps(n,k) if max(e)>=2]; rows=[]
    for a in E:
        f=poly([V[i] for i in range(n) for _ in range(a[i])],p,k)
        rows.append([f.get(e,0) for e in E])
    return rows

def check_compounds():
    rng=Random(12172026); count=0; mixed_count=0
    for p in (5,7,11):
        for n in range(2,7):
            for _ in range(8):
                while True:
                    A=[[rng.randrange(p) for j in range(n)] for i in range(n)];V=inverse(A,p)
                    if V is not None:break
                F=poly(A,p,2)
                for k in range(1,min(3,n-1)+1):
                    U=list(combinations(range(n),k)); Z=list(combinations(range(n),n-k));
                    C=compound(A,k,p); D=compound(A,n-k,p)
                    order=[Z.index(tuple(j for j in range(n) if j not in s)) for s in U]
                    E=repeated_block(V,k,p); nullity=len(E)-rank(E,p)
                    assert len(U)-rank(C,p)==nullity
                    M=[]
                    for i,s in enumerate(U):
                        row=[]
                        for j,t in enumerate(Z):
                            a=sum(C[h][i]*D[order[h]][j] for h in range(len(U)))%p
                            e=tuple(int(l in s)+int(l in t) for l in range(n))
                            assert a==pow(2,len(set(s)&set(t)),p)*F.get(e,0)%p
                            row.append(a)
                        M.append(row)
                    assert rank(M,p)>=rank(D,p)-nullity
                    for omitted in range(n):
                        ids=[j for j,t in enumerate(Z) if omitted not in t]
                        D0=[[r[j] for j in ids] for r in D]; M0=[[r[j] for j in ids] for r in M]
                        assert rank(M0,p)>=rank(D0,p)-nullity
                        mixed_count+=1
                    count+=1
    print('compound rank/identity cases',count,'PASS; mixed-column inequalities',mixed_count,'PASS',flush=True)

def check_weighted():
    rng=Random(17122026);count=0
    for p in (5,7,11):
        # n=5, all supports of the repeated restriction M on n-1 variables.
        for s in range(1,5):
            M=[int(j<s) for j in range(4)]
            for _ in range(80):
                while True:
                    U=[[rng.randrange(p) for j in range(4)] for _ in range(3)]
                    if rank([M]+U,p)==4:break
                assert poly([M,M]+U,p,2),(p,s,U)
                count+=1
    for p,n in ((5,5),(5,6),(7,7),(7,8),(11,5),(11,6)):
        M=[1]*(n-1)
        for _ in range(24):
            while True:
                U=[[rng.randrange(p) for j in range(n-1)] for _ in range(n-2)]
                if rank([M]+U,p)==n-1:break
            assert poly([M,M]+U,p,2),(p,n,U)
            count+=1
    print('weighted independent basis cases',count,'PASS',flush=True)

if __name__=='__main__':
    check_compounds();check_weighted()
