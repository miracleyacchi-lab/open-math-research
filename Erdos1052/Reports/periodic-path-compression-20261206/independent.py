#!/usr/bin/env python3
"""Independent integer checks of affine word, prime recurrence, and group selection."""
from itertools import product
from math import prod, gcd, isqrt
from fractions import Fraction
from collections import Counter
import json
C=Counter()
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
# Exhaustive small affine words; repeated word closed form checked directly.
for d in range(1,4):
    for word in product((2,4,8,10,20),repeat=d):
        A=prod(word);B=sum(prod(word[j+1:]) for j in range(d))
        for p in (3,7,11,13,19,31):
            x=p
            for k in range(1,5):
                for m in word:x=m*x-1
                T=A**k
                assert (A-1)*x==T*(A-1)*p-B*(T-1)
                C['word_checks']+=1
            # Small genuine repeated prime words. Trial division, no probabilistic decision.
            x=p; ok=True
            for m in word*2:
                x=m*x-1
                if x>10**7 or x==5 or not prime(x):ok=False;break
            if ok:C['genuine_prime_word_examples']+=1
# Enumerate all subsets removed as pure zero groups, small 2,5-smooth factors.
for r in range(0,4):
    for A in product((2,4,8,10),repeat=r):
        terms=[(-1)**(r-sum(bits))*prod(a for a,b in zip(A,bits) if b)
               for bits in product((0,1),repeat=r)]
        assert sum(terms)==prod(a-1 for a in A)
        for mask in range(1<<len(terms)):
            if sum(t for i,t in enumerate(terms) if mask>>i&1):continue
            remaining=[abs(t) for i,t in enumerate(terms) if not(mask>>i&1)]
            assert remaining and max(remaining)*4**r>=prod(A)
            C['all_pure_subset_checks']+=1
# Independent rational proof constants (small finite ranges only).
for qd in range(1,5001):
    b=16
    while 2**(b//2-8)<64*qd:b+=2
    assert Fraction(8,2**(b//2))+Fraction(2,2**b)<Fraction(1,qd)
    C['cutoff_checks']+=1
for p in range(3,100):
    if p==5 or not prime(p):continue
    for d in range(1,3):
        for word in product((2,4,8,10,20),repeat=d):
            x=0
            for k in range(1,p+1):
                for m in word:x=(m*x-1)%p
                if x==0:break
            assert x==0 and k<=p
            C['period_checks']+=1
print(json.dumps(dict(sorted(C.items())),indent=2))
