#!/usr/bin/env python3
"""Independent exact arithmetic verification: Mobius vs division, integer Young bounds."""
from fractions import Fraction as Q
from math import prod,isqrt
from random import Random
import json
import sympy as sp

def f(b,d):
    value=Q(1)
    for k in sp.divisors(d):
        mu=int(sp.mobius(d//k))
        if mu:value*=Q(2**(b*k)+1)**mu
    assert value.denominator==1
    return value/2**(b*int(sp.totient(d)))

norm=0
for b in (1,2,4,8):
  for d in range(1,402,2):
    assert Q(5,9)<=f(b,d)<=Q(9,5);norm+=1
# Test the telescoping factor bound and whole products for arbitrary sorted odd integers.
rng=Random(4); products=0; young=0; cutoffs=0
for _ in range(5000):
    k=rng.randrange(21);qs=sorted(rng.sample(range(3,1000,2),k))
    assert prod(q*q for q in qs)<= (2*k+1)*prod((q-1)**2 for q in qs); products+=1
# Synthetic integer values satisfying the exact hypotheses of the aggregate comparison.
# lambda=sqrt(2*k+1) never computed numerically: D^2(2k+1)>=n^2, and compare the mass gap by squaring.
for _ in range(50000):
    n=rng.randrange(1,1000000);k=rng.randrange(60);B=rng.randrange(200);r=rng.randrange(B+1) if B else 0
    D=isqrt(n*n//(2*k+1))
    while D*D*(2*k+1)<n*n:D+=1
    gap=D-7*(1+B)
    if gap>=0 and gap*gap>=2*n*r*B:continue
    assert n<(14*(1+B)+2*r*B)*(2*k+1)
    young+=1
for C in range(1,10001):
    j=1
    while C*(2*j+1)>2**j:j+=1
    J=C.bit_length()+(8*(C.bit_length()+1)).bit_length()
    assert j<=J and 2**J<=32*C*(C.bit_length()+1)
    assert all(C*(2*i+1)<=2**i for i in range(j,j+12))
    cutoffs+=1
print(json.dumps(dict(independent_normalizations=norm,odd_product_controls=products,compatible_aggregate_controls=young,independent_cutoff_controls=cutoffs),indent=2))
