#!/usr/bin/env python3
"""Exact integer/Fraction regressions, not a proof of H2 or a prime search."""
from fractions import Fraction as Q
from math import prod, isqrt
from itertools import combinations, product
import json


def factor(n):
    out = {}
    p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1; n//=p
        p+=1
    if n>1: out[n]=out.get(n,0)+1
    return out


def divisors(n):
    ds=[1]
    for p,k in factor(n).items(): ds=[d*p**j for d in ds for j in range(k+1)]
    return sorted(ds)


def mu(n):
    f=factor(n)
    return 0 if any(k>1 for k in f.values()) else (-1)**len(f)


def normalized(d):
    # Phi_(4d)(2) divided by 2^(2 phi(d)), via normalized binomials
    return prod((1+Q(1,4**k))**mu(d//k) for k in divisors(d))


def envelopes(x):
    assert x>=64
    lo=(1+Q(1,x))*(1-Q(1,15*x))
    hi=(1+Q(1,x))/(1-Q(1,15*x))
    assert 1+Q(9,10*x)<lo<=hi<1+Q(11,10*x)
    assert Q(1,1)/(1-Q(11,15*x))<lo
    assert (1+Q(1,2*x-1))*(1+Q(1,5*x//4-1))>hi
    assert 1+Q(1,x//2-1)>hi
    assert 1+Q(1,5*x//16-1)>hi
    return lo,hi


def packet_checks():
    counts={'positive':0,'negative':0,'empty':0,'one_budget_arithmetically_eligible':0}
    for d in range(1,2002,2):
        sign=mu(d)
        if not sign: continue
        rnorm=normalized(d)
        D=2*d*prod(Q(p-1,p) for p in factor(d)); assert D.denominator==1
        q=rnorm*2**int(D); assert q.denominator==1
        if d==1:
            assert q==5; counts['empty']+=1; continue
        if sign==-1:
            assert Q(59,75)<=rnorm<=Q(48,59)
            # For W=1 no H-D integer makes 1<=F<3/2.
            assert Q(5,8)<rnorm and Q(5,4)/rnorm>Q(3,2)
            counts['negative']+=1
        else:
            r=min(factor(d)); x=4**r; lo,hi=envelopes(x)
            assert 1<rnorm<Q(5,4)
            F=Q(5,4)/rnorm
            assert lo<=F<=hi
            counts['positive']+=1
            counts['one_budget_arithmetically_eligible']+=1
    return counts


def capacity(k):
    # all nonempty even subsets of k ordered distinct odd primes
    # grouped by least index i: 2^(k-i-2) for i<=k-2.
    groups=[0]*k
    for j in range(2,k+1,2):
        for S in combinations(range(k),j): groups[S[0]]+=1
    expect=[2**(k-i-2) if i<=k-2 else 0 for i in range(k)]
    assert groups==expect
    cap=sum(min(2,n) for n in groups)
    if k>=2: assert cap==2*k-3
    return groups,cap


def main():
    counts=packet_checks()
    for r in range(3,402,2): envelopes(4**r)
    capacities={str(k):capacity(k)[1] for k in range(1,17)}
    # Enumerate all per-minimum-prime capacity patterns, independently checking
    # the derived count lower bound, without claiming any is realizable.
    patterns=0
    for k in range(2,10):
        groups,cap=capacity(k); N=2**k
        for picks in product(*(range(min(2,g)+1) for g in groups)):
            for pure in (0,1):
                assert 1+2*(N-1)-2*pure-sum(picks)>=2*N-2*k
                patterns+=1
    congruence=[]
    for r in range(19,5000,15):
        if factor(r)!={r:1}: continue
        assert (2*r+1)%3==0 and 2*r+1>3
        assert (5*pow(4,r-1,11)-1)%11==0
        assert r>3
        congruence.append(r)
    # Genuine controls: known n=60,87360 have a=2,6 and e=1.
    controls=[]
    for a,e,P in [(2,1,[3]),(6,1,[3,7,13])]:
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
        X=1 # source 5, and no p+1 in binary component divisible by 5
        assert all((p+1)%5 for p in P)
        controls.append({'a':a,'e':e,'X':X})
    assert 2**7-1==127 and 5*4**2-1==79
    assert factor(127)=={127:1} and factor(79)=={79:1}
    print(json.dumps(dict(packet_checks=counts,envelope_regressions=200,
          capacities=capacities,relaxed_budget_patterns=patterns,
          simultaneous_composite_minimum_primes=congruence,
          genuine_controls=controls),sort_keys=True,indent=2))

if __name__=='__main__': main()
