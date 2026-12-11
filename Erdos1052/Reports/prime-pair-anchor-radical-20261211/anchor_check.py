#!/usr/bin/env python3
"""Exact regression for the abstract prime-pair argument (not UPN witnesses)."""
from math import isqrt, lcm, prod
from fractions import Fraction as F
from itertools import combinations
from random import Random
from functools import lru_cache

A=2**44
C=150*A*A+30*A+1
assert C<2**96
# Matveev coefficient: 3**4.5 < 3**5; heights bounded by 1,2,2.
assert F(7,5)*30**6*3**5*4<10**12

def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))

@lru_cache(None)
def order(b,q):
    d=q-1;n=d;f=2;facs=[]
    while f*f<=n:
        if n%f==0:
            facs.append(f)
            while n%f==0:n//=f
        f+=1
    if n>1:facs.append(n)
    for r in facs:
        while d%r==0 and pow(b,d//r,q)==1:d//=r
    assert pow(b,d,q)==1
    return d

def check(ps,A,extra):
    ps=sorted(ps);P=ps[-1];r=len(ps)
    pairs=list(combinations(ps,2));bad=set(extra)
    for q,p in pairs:
        if min(q,lcm(order(2,q),order(2,p)),lcm(order(5,q),order(5,p)))>=A*(1+(q*p).bit_length()):
            bad.add((q,p))
    R=len(bad);D=isqrt(2*R);D+=D*D<2*R
    C=150*A*A+30*A+1
    if r<=D:
        assert prod(ps)<=P**(C+2*D)
        return False,0
    degrees={p:0 for p in ps}
    for q,p in bad:degrees[q]+=1;degrees[p]+=1
    anchor=next(p for p in reversed(ps[-D-1:]) if degrees[p]<=D)
    assert sum(p>anchor for p in ps)<=D
    T=A*(1+2*anchor.bit_length())
    good=0
    for q in ps:
        if q>=anchor or q<=T or (q,anchor) in bad:continue
        good+=1
        assert any(any(pow(b,k*order(b,anchor),q)==1 for k in range(1,T//order(b,anchor)+1)) for b in (2,5))
    assert prod(ps)<=P**(C+2*D)
    assert sum(ps)*P.bit_length()<=C*2*P*P.bit_length() # elementary weak count control
    return True,good

if __name__=='__main__':
    rng=Random(1052)
    small=[p for p in range(7,400) if prime(p) and p%6==1]
    large=[p for p in range(10007,11000) if prime(p) and p%6==1]
    anchors=trivial=good=0
    for _ in range(240):
        ps=sorted(rng.sample(small+large,rng.randint(2,15)))
        aa=rng.randint(1,4)
        extra=[z for z in combinations(ps,2) if rng.randrange(9)==0]
        ok,g=check(ps,aa,extra);anchors+=ok;trivial+=not ok;good+=g
    # Nontrivial good-pair profiles: distinct prime divisors of a single
    # short 2^m-1 (exact finite factorization).
    for m in range(2,36):
        n=2**m-1;fac=[];p=2
        while p*p<=n:
            if n%p==0:
                if p>=7 and p%6==1:fac.append(p)
                while n%p==0:n//=p
            p+=1 if p==2 else 2
        if n>=7 and n%6==1:fac.append(n)
        if len(fac)>=2:
            ok,g=check(fac,2,[]);anchors+=ok;trivial+=not ok;good+=g
    print('exact_constants PASS; anchor_cases',anchors,'trivial_cases',trivial,'good_large_neighbors',good)
    print('PASS: finite regression only; theorem follows from the written proof.')
