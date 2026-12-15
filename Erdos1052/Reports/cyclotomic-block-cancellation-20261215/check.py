#!/usr/bin/env python3
"""Exact finite controls for the all-size grouping lemma (not an exponent search)."""
from fractions import Fraction as F
from math import prod,isqrt,gcd
from itertools import product
from functools import reduce

def factor(n):
    r={}; p=2
    while p*p<=n:
        if n%p==0:
            k=0
            while n%p==0: n//=p; k+=1
            r[p]=k
        p+=1
    if n>1:r[n]=1
    return r

def divs(n):
    return sorted(prod(v) for v in product(*[[p**j for j in range(k+1)] for p,k in factor(n).items()]))
def mu(n):
    f=factor(n)
    return 0 if any(k>1 for k in f.values()) else (-1)**len(f)
def phi(n):
    r=n
    for p in factor(n):r=r//p*(p-1)
    return r
def norm(d,z):
    return prod((1+F(1,z**k))**mu(d//k) for k in divs(d))

def partition(u,K):
    if u<K:return []
    fac=factor(u)
    for q,v in fac.items():
        if q**v>=K:
            j0=1
            while q**j0<K:j0+=1
            assert j0<=v
            out=[]
            for d in divs(u//q**v):
                out.append(([d*q**j for j in range(j0+1)],d,q**j0))
                for j in range(j0+1,v+1):
                    out.append(([d*q**j],d*q,q**(j-1)))
            return out
    b=1
    for q,v in fac.items():
        b*=q**v
        if b>=K:break
    assert K<=b<K*K and gcd(b,u//b)==1
    return [([d*s for s in divs(b)],d,b) for d in divs(u//b)]

npart=ngroup=nident=0
for u in range(1,2000,2):
    for K in range(3,45):
        groups=partition(u,K)
        if u<K:
            assert not groups and len(divs(u))<=2*isqrt(K)
            continue
        assert sorted(k for I,d,b in groups for k in I)==divs(u)
        for I,d,b in groups:
            assert b>=K and any(k>1 for k in I) and len(I)<=2*K
            assert sum(phi(k) for k in I)==b*phi(d)
            if len(I)>1:
                assert gcd(d,b)==1 and sorted(I)==[d*j for j in divs(b)]
            else:
                assert I[0]==d*b
            ngroup+=1
            if u<150 and K<16:
                for x in (2,5):
                    assert prod(norm(k,x) for k in I)==norm(d,x**b)
                    assert abs(norm(d,x**b)-1)<F(4,x**b)
                    nident+=1
        npart+=1
print("partition controls:",npart,"groups:",ngroup)
print("exact rational normalization identities:",nident)
# Independent polynomial-coefficient check of the entire normalized identity.
# Phi_(2d)(z) is constructed by exact monic polynomial division of z^d+1.
def mul(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):C[i+j]+=a*b
    return C
def monicdiv(A,B):
    A=A[:]; Q=[0]*(len(A)-len(B)+1)
    for i in range(len(Q)-1,-1,-1):
        Q[i]=A[i+len(B)-1]
        for j,b in enumerate(B):A[i+j]-=Q[i]*b
    assert not any(A)
    return Q
P={}
for d in range(1,300,2):
    P[d]=monicdiv([1]+[0]*(d-1)+[1],reduce(mul,(P[k] for k in divs(d) if k<d),[1]))
pc=0
for u in range(1,150,2):
    for K in range(3,16):
        for I,d,b in partition(u,K):
            L=reduce(mul,(P[k] for k in I),[1])
            R=[0]*(b*(len(P[d])-1)+1)
            for k,v in enumerate(P[d]):R[b*k]=v
            assert L==R
            pc+=1
print("independent polynomial identities:",pc)
# Bound on Matveev constant: replace 2**4.5 by 32 and both height bounds by 1,2.
assert F(7,5)*30**5*32*2<10**10
print("Matveev constant upper check: PASS")
print("All controls PASS; proofs are all-size, tests only guard identities and grouping.")
# Check abstract anchored low-charge profiles for cube independence and
# all-exponent truncation. These are finite controls, not actual UPN.
from random import Random
rng=Random(1052)
profiles=0
for u in (3**3*5**2*7, 3**2*7**2*11*13, 3*5*7*11*13, 3**5*5**2):
    D=divs(u); fac=factor(u)
    for K in (5,8,12,20):
        R=[q for q in fac if q>=K]
        small=1
        for q,v in fac.items():
            if q<K:
                j=1
                while q**j<K:j+=1
                small*=1+min(v,j)
        g=1 if not R else 2**(len(R)-1)
        for _ in range(100):
            # Pick arbitrary low set, then mark enough vertices so that
            # the remaining low set satisfies all singleton and edge constraints.
            low={d for d in D if rng.random()<0.6}
            anchor={d for d in low if any(q**(j-1)>=K for q,j in factor(d).items())}
            for q in R:
                for d in D:
                    if d%q==0 or d*q not in low or d not in low:continue
                    if d not in anchor and d*q not in anchor:
                        anchor.add(rng.choice((d,d*q)))
            assert len(low)<=len(anchor)+small*g
            profiles+=1
print("local anchor cube controls:",profiles)
