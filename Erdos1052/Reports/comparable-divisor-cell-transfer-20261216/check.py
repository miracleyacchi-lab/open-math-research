#!/usr/bin/env python3
from fractions import Fraction as F
from math import prod, gcd, isqrt
def ds(n): return [d for d in range(1,n+1) if n%d==0]
def fac(n):
    out={}; p=2
    while p*p<=n:
        while n%p==0: out[p]=out.get(p,0)+1; n//=p
        p+=1
    if n>1: out[n]=out.get(n,0)+1
    return out
def mob(n):
    f=fac(n)
    return 0 if any(v>1 for v in f.values()) else (-1)**len(f)
def phi(n):
    return n*prod(F(p-1,p) for p in fac(n))
def rad(n): return prod(fac(n))
def packet(b,f,h):
    return prod(F(b**(f*d)+1)**mob(h//d) for d in ds(h))
cells=0; partitions=0
for b in (2,3,5,7):
    for f in range(1,10):
        for M in range(1,72,2):
            divisors=ds(M); orig=ds(f*M//(f&-f)); fd=f//(f&-f); G=f&-f
            P={k:packet(b,G,k) for k in orig}
            Q={h:packet(b,f,h) for h in divisors}
            assert prod(Q.values())==b**(f*M)+1
            for h in divisors:
                assert Q[h].denominator==1 and Q[h]>1
                assert Q[h]==prod(v for k,v in P.items() if k//gcd(k,fd)==h)
                if h>1:
                    if b%2: assert Q[h].numerator%2==1
                    x=F(1,b**(f*(h//rad(h))))
                    scaled=Q[h]/b**int(f*phi(h))
                    assert scaled==prod((1+x**d)**mob(rad(h)//d) for d in ds(rad(h)))
                    cells+=1
            defects={h//rad(h) for h in divisors}
            assert len(defects)==prod(fac(M).values())
            partitions+=1
for m in range(3,200):
    x=F(1,2**m)
    lo=1-x/2-x*x/(1-x*x)
    hi=F(2,3)/(1-x/2)
    assert lo>F(9,10) and hi<=F(32,45) and hi<lo
    assert x*x/3+x*x/(1-x*x)<x/2
print(f"PASS partitions={partitions} nonbase_cells={cells} pure_band_checks=197")

