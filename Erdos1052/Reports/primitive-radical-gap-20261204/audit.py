#!/usr/bin/env python3
"""Independent cyclotomic evaluation using divisor Möbius formula; exact rational checks."""
import json, math, itertools
from fractions import Fraction as Q
from functools import lru_cache
import sympy as sp

@lru_cache(None)
def mobfac(b,d):
    # No recursive cyclotomic integer division from verify.py.
    out=Q(1)
    for j in sp.divisors(d):
        mu=int(sp.mobius(d//j))
        if mu:out *= Q(5**(b*j)+1)**mu
    assert out.denominator==1
    return out.numerator

@lru_cache(None)
def f(b,d): return Q(mobfac(b,d),5**(b*int(sp.totient(d))))

count=0; targets=0; split=0; norm=0
for b in (1,2,4,8):
    for d in range(1,202,2):
        fac=sp.factorint(d); R=math.prod(fac); m=b*d//R; x=Q(1,5**m)
        A=mobfac(b,d); g=f(b,d)
        assert A>2 and A%5 and (A%4==2 if d==1 else A%2==1)
        assert Q(3,4)<=g<=Q(4,3) and abs(g-1)<=x/(1-2*x)
        norm+=1
        # Reconstruct f directly by product over all divisors of squarefree part.
        raw=math.prod((1+x**v)**int(sp.mobius(R//v)) for v in sp.divisors(R))
        assert raw==g
        count+=1
        for d0 in sp.divisors(d):
            if d0==d:continue
            q=d//d0; qf=sp.factorint(q)
            if math.gcd(q,d0)!=1 or any(j!=1 for j in qf.values()):continue
            r=min(qf); eps=(-1)**len(qf); H=b*int(sp.totient(d0)); F0=f(b,d0)
            E=g/F0**eps
            # Independently bound the relative discrepancy by the full geometric tail.
            assert abs(E-1)<2*x**r
            split+=1
            for c in range(1,9):
                for z in range(c+1):
                    t=Q(2**c,5**z)/F0**eps
                    B=t.denominator
                    assert 1<B<=5**(H+c+1)
                    assert (5**(H+c)*mobfac(b,d0))%B==0
                    if eps==-1: assert B==5**(H+z)
                    else: assert B% (mobfac(b,d0)//math.gcd(mobfac(b,d0),2**c))==0
                    targets+=1
print(json.dumps(dict(normalized=norm,independent_mobius_products=count,tail_splits=split,target_denominator_checks=targets),indent=2))
