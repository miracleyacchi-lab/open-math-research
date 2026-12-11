#!/usr/bin/env python3
"""Exact finite regression for divisor-upset counting (not a UPN search)."""
from fractions import Fraction as F
from math import prod, gcd, lcm
from itertools import product
from collections import Counter
from sympy import mobius, totient, divisors, n_order, factorint, isprime
import json

C=2**45
count=Counter()
# Exact cyclotomic/Mobius normalization; independently recover from 5^d+1.
Q={}
for d in range(1,302,2):
    ds=list(map(int,divisors(d)))
    q=(5**d+1)//prod(Q[f] for f in ds if f<d)
    assert q*prod(Q[f] for f in ds if f<d)==5**d+1
    Q[d]=q
    if d==1: continue
    rad=prod(map(int,factorint(d)))
    m=d//rad
    s=m if m>1 else min(map(int,factorint(d)))
    f=F(q,5**int(totient(d)))
    mob=prod((1+F(1,5**k))**int(mobius(d//k)) for k in ds)
    assert f==mob
    gamma=F(1) if m>1 else F(5,6)**int(mobius(d))
    assert abs(gamma*f-1)<F(5,2*5**s)
    count['cyclotomic_normalizations']+=1
# Test witness capacities using exact orders and integer inequalities, no floating logs.
for A in [7,13,19,31,37,49,91,133,169,217,343,1001,2401]:
    o2=int(n_order(2,A));o5=int(n_order(5,A))
    assert 2**o2>A and 5**o5>A
    for H in (4,8,16,32,64,100,128,256):
        W=0
        while 5**(W+1)<=2**H: W+=1
        labels2=[2**(z+1)-1 for z in range(o2,H+1,o2) if 2**(z+1)-1<=2**H]
        labels5=[2*5**w-1 for w in range(o5,W+1,o5) if 2*5**w-1<=2**H]
        assert len(labels2)<=H//o2 and len(labels5)<=W//o5
        assert A**(len(labels2)+len(labels5))<=2**(2*H)
        assert set(labels2).isdisjoint(labels5)
        count['order_capacity_checks']+=1
        count['candidate_labels']+=len(labels2)+len(labels5)
# Synthetic exponent profiles, all divisors enumerated. Vectors of exponents
# are arbitrary; we never assert their cyclotomic packets can occur in a UPN.
ps=(7,13,19,31,37)
for r in range(1,len(ps)+1):
    primes=ps[:r]
    for ms in product(range(1,4),repeat=r):
        e=prod(p**m for p,m in zip(primes,ms))
        S=prod(p**(m-1) for p,m in zip(primes,ms))
        ds=[]
        for js in product(*(range(m+1) for m in ms)):
            d=prod(p**j for p,j in zip(primes,js))
            sd=prod(p**max(0,j-1) for p,j in zip(primes,js))
            ds.append((d,sd,js))
        assert len(ds)==prod(m+1 for m in ms)
        P=primes[-1]
        sdmap={d:sd for d,sd,j in ds}
        # all distinct thresholds at selected quantiles and exact upper boundary
        vals=sorted({sd for _,sd,_ in ds})
        thresholds=sorted({1,2,S,max(1,S-1),*vals[::max(1,len(vals)//6)]})
        for T in thresholds:
            high=[(d,sd,j) for d,sd,j in ds if sd>T]
            highA=[d for d,sd,j in high if d%P==0]
            image=[lcm(d,P) for d,sd,j in high]
            assert set(image)==set(highA)
            assert max(Counter(image).values(),default=0)<=2
            assert all(sdmap[lcm(d,P)]==sd for d,sd,j in high)
            assert len(high)<=2*len(highA)
            H=len(high)
            if S>T:
                n_simple=ms.count(1)
                assert H>=2**n_simple
                # Every removal of a simple prime or a small repeated prime
                # gives another high divisor.
                removals=[p for p,m in zip(primes,ms) if m==1 or p*T<S]
                assert H>=1+len(removals)
                # S <= T^((r-H+1)/(r-H)) when r>H, exactly.
                if r>H:
                    assert S**(r-H)<=T**(r-H+1)
                    count['powerful_part_refinements']+=1
            # Repeat part of all multiples of a nonsquarefree anchor is high.
            for p,m in zip(primes,ms):
                for j in range(2,m+1):
                    A=p**j
                    if p**(j-1)>T:
                        actual=sum(d%A==0 for d,_,_ in high)
                        assert actual==sum(d%A==0 for d,_,_ in ds)
                        assert actual==(m-j+1)*prod(mm+1 for pp,mm in zip(primes,ms) if pp!=p)
                        count['repeated_anchor_controls']+=1
            count['divisor_upset_profiles']+=1
            count['divisor_memberships']+=len(ds)
        count['exponent_profiles']+=1
# Safe explicit constants for selecting a high-prime block.
for k in range(0,1025):
    Bmax=2**k-1
    r=53+k
    assert 2**(r-1)>Bmax+2*C*(r+1)
    count['block_bound_thresholds']+=1
# sqrt(U)>C(1+2 log2 U) for U>=2^106; on dyadic bands use
# sqrt(U)>=2^(L/2), T(U)<C(1+2(L+1)) with L=floor(log2 U).
# Squared integer comparison for all bands from L=106; then monotonic by induction.
assert 2**106>C*C*(1+2*107)**2
for L in range(106,1200):
    assert 2*(1+2*(L+1))**2>(1+2*(L+2))**2
    count['repeated_anchor_thresholds']+=1
print(json.dumps(dict(sorted(count.items())),sort_keys=True))
print('PASS: exact finite regressions only; no UPN existence or global finiteness claim')
