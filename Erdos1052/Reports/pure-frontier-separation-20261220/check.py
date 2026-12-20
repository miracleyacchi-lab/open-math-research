#!/usr/bin/env python3
"""Exact frontier proof certificate. No external libraries or probable-prime tests."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod
import json

HIGH_CAP = 5_000_000_000_000
LOW_CAP = 100_000_000_000_000

def sieve(n):
    a = bytearray(b'\x01') * (n+1)
    a[:2] = b'\x00\x00'
    for p in range(2, isqrt(n)+1):
        if a[p]:
            a[p*p::p] = b'\x00' * ((n-p*p)//p+1)
    return [p for p in range(2,n+1) if a[p]]

PRIMES = sieve(isqrt(LOW_CAP))

@lru_cache(None)
def prime(n):
    assert 2 <= n <= LOW_CAP
    for p in PRIMES:
        if p*p > n:
            return True
        if n % p == 0:
            return n == p
    return True


def verify(Q, eps, cap, label):
    # direct exact multiplication of abundance factors; roots tracked separately.
    stack = [((), F(1), 1, 0)]
    nodes = candidates = equal = over = depth = maxp = maxbound = 0
    min_gap = F(1)
    while stack:
        roots, f, last, d = stack.pop()
        nodes += 1
        depth = max(depth, d)
        maxp = max(maxp, last)
        gap = 1-f/Q
        min_gap = min(min_gap, gap)
        assert gap > eps, (label, roots, last, gap)
        bound = (2*len(roots)+4)//(gap-eps)-1
        maxbound = max(maxbound,bound)
        assert bound <= cap, (label, bound)
        assert nodes <= 10000 and d <= 100, 'abort, NOT a proof'
        if bound <= last:
            continue
        for k in range(len(roots)+1):
            for children in combinations(roots,k):
                z = 2*prod(children)
                while z-1 <= last:
                    z *= 2
                while z-1 <= bound:
                    p = z-1
                    candidates += 1
                    if prime(p):
                        f2 = f*F(z,p)
                        if f2 < Q:
                            rr = tuple(r for r in roots if r not in children)+(p,)
                            stack.append((rr,f2,p,d+1))
                        elif f2 == Q:
                            equal += 1
                        else:
                            over += 1
                    z *= 2
    assert min_gap > eps
    return dict(target=label,nodes=nodes,depth=depth,max_bound=maxbound,
                max_prime=maxp,candidates=candidates,equal=equal,over=over,
                min_gap=str(min_gap))


def main():
    hi = F(1,150_000_000_000)
    lo = F(3,10_000_000_000_000)
    assert F(1,2**38)+hi+hi*hi+2*hi/(1-hi)<F(1,4*10**10)
    assert lo+lo*lo+2*lo/(1-lo)<F(1,10**12)
    records=[verify(F(2),F(1,4*10**10),HIGH_CAP,'Q=2')]
    for a in range(1,38):
        records.append(verify(F(2**(a+1),2**a+1),F(1,10**12),LOW_CAP,'a='+str(a)))
    print(json.dumps(records,sort_keys=True,separators=(',',':')))
    print('PASS',len(records),'targets',sum(r['nodes'] for r in records),'states',sum(r['candidates'] for r in records),'candidate labels')

if __name__=='__main__': main()
