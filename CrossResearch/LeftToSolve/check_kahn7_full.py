#!/usr/bin/env python3
"""Exact finite regressions for the seven-form sparse-support paper proof.
These checks corroborate the algebraic arguments; they do not replace them.
Python 3 + sympy (for the symbolic 6x6 determinant only).
"""
from itertools import combinations, combinations_with_replacement, product
from math import comb


def rank_mod(A, p):
    A = [[x % p for x in r] for r in A]
    if not A: return 0
    r = 0
    for j in range(len(A[0])):
        k = next((k for k in range(r, len(A)) if A[k][j]), None)
        if k is None: continue
        A[k], A[r] = A[r], A[k]
        inv = pow(A[r][j], -1, p)
        A[r] = [a * inv % p for a in A[r]]
        for k in range(r + 1, len(A)):
            c = A[k][j]
            if c: A[k] = [(a-c*b)%p for a,b in zip(A[k],A[r])]
        r += 1
        if r == len(A): break
    return r


def cat_hyperplane(b):
    # Basis: five pure-square differential operators, then ten mixed pairs.
    E = list(combinations(range(5),2))
    C = [[2*b[i]*int(i not in e) for e in E] for i in range(5)]
    M = []
    for e in E:
        row=[]
        for f in E:
            S=set(e)&set(f)
            if e==f: z=0
            elif S: z=2*b[next(iter(S))]
            else: z=1+sum(b[i] for i in set(e)|set(f))
            row.append(z)
        M.append(row)
    return [[0]*5+C[i] for i in range(5)]+[[C[i][j] for i in range(5)]+M[j] for j in range(10)]


def e2(z): return sum(z[i]*z[j] for i,j in combinations(range(len(z)),2))


def squarezero_direction(b,t,z,p):
    a=1+b
    if (2*b*e2(z))%p: return False
    for k,l in combinations(range(4),2):
        if (z[k]*z[l]+a*t*(z[k]+z[l])+b*t*t)%p: return False
    for i in range(4):
        w=[z[j] for j in range(4) if j!=i]
        if (4*b*t*sum(w)+2*a*e2(w))%p: return False
    return True


def check_quartics():
    for p in (5,7,11):
        n=0
        for b in combinations_with_replacement(range(p),5):
            h=sum(v!=0 for v in b)
            r=rank_mod(cat_hyperplane(b),p)
            if h==0: assert r==10,(p,b,r)
            if h>=2: assert r>=2*h+5,(p,b,r)
            n+=1
        print('hyperplane quartic ranks',p,n,'PASS',flush=True)
        n=0
        for b in range(1,p):
            # t=1 checks all directions with nonzero first coordinate up to scale;
            # t=0 is checked without normalization.
            for t in (0,1):
                for z in product(range(p),repeat=4):
                    actual=squarezero_direction(b,t,z,p)
                    expected=(t==0 and sum(x!=0 for x in z)<=1)
                    assert actual==expected,(p,b,t,z,actual)
                    n+=1
        print('one-ratio square-zero directions',p,n,'PASS',flush=True)


def check_regular_patterns():
    triples=list(combinations(range(7),3)); sets=[set(t) for t in triples]
    neighbors=[[j for j,T in enumerate(sets) if len(S&T)!=1] for S in sets]
    # Relabel to fix one zero triple {0,1,2}; recurse over nondecreasing columns.
    deg=[1,1,1,0,0,0,0]; count=0
    def rec(chosen,start):
        nonlocal count
        if len(chosen)==7:
            assert deg==[3]*7
            from collections import Counter
            counts=sorted(Counter(chosen).values())
            assert counts==[1,1,1,1,3], chosen
            count+=1;return
        remain=7-len(chosen)
        if any(3-d>remain for d in deg):return
        for j in range(start,len(triples)):
            if any(j not in neighbors[k] for k in set(chosen)):continue
            if any(deg[i]==3 for i in triples[j]):continue
            for i in triples[j]:deg[i]+=1
            rec(chosen+[j],j)
            for i in triples[j]:deg[i]-=1
    rec([0],0)
    assert count==5, count # repeated triple contains all of first triple or is disjoint
    print('regular zero-set multiset patterns with first triple fixed',count,'PASS',flush=True)


def check_binary_pair():
    import sympy as s
    a,b=s.symbols('a b'); y,z=s.symbols('y z')
    L=[y,y,z,z,y+a*z,y+b*z]
    C=s.zeros(6)
    for i,j in combinations(range(6),2):
        F=s.Poly(s.prod(L[k] for k in range(6) if k not in (i,j)),y,z)
        C[i,j]=C[j,i]=F.coeff_monomial(y**2*z**2)
    assert s.factor(C.det()+9*a*a*b*b)==0
    print('symbolic binary-pair determinant',s.factor(C.det()),'PASS',flush=True)


if __name__=='__main__':
    check_binary_pair();check_quartics();check_regular_patterns()
