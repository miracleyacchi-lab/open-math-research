"""Finite sanity checks for stable.md. Uses SymPy only for primes below 2**64."""
from math import lcm, prod
from fractions import Fraction
from sympy import primerange, isprime
from sympy.ntheory.modular import crt

def valuation(n, p):
    assert n > 0
    h = 0
    while n % p == 0:
        h += 1
        n //= p
    return h

def check(j):
    P = list(primerange(5,j+1))
    T = []
    value = Fraction(1)
    for p in P:
        if p > 5 and p%3 == 1 and all((p+1)%q for q in T) and value*(p+1) < 2*p:
            T.append(p)
            value *= Fraction(p+1,p)
    M = lcm(*(q-1 for q in P))
    a = M
    while a < j or a < 2*len(P)+3:
        a += M
    blocks = {2:2**a, **{q:q if q in T else q**a for q in P}}
    m = prod(blocks.values())
    D = prod(x+1 for x in blocks.values())
    assert D < 2*m
    h = {q:valuation(2*m,q)-valuation(D,q) for q in blocks}
    assert min(h.values()) > 0
    r, step = map(int,crt([3]+[q**(h[q]+1) for q in h],
                         [1]+[q**h[q]-1 for q in h]))
    while r < 2**64 and (r<=2*m or not isprime(r)):
        r += step
    assert r < 2**64
    sigma = D*(r+1)
    n = m*r
    assert sigma < 2*n and sigma%r and n%3
    for q in primerange(2,j+1):
        assert valuation(sigma,q)==valuation(2*n,q)
    print(j,T,a,r,n,sigma)
for j in range(5,11):
    check(j)
