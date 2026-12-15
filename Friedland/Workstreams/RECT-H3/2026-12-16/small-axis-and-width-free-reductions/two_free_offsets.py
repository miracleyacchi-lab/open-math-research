#!/usr/bin/env python3
"""Exact scalar replay for TWO_FREE_OFFSETS. No sampled tangent ranks."""
from fractions import Fraction as Q
for k, u, alpha in [(10, Q(10)/(Q(140,3)+4), Q(70,100)),
                    (12, Q(10,54), Q(70,100)),
                    (9, Q(26,100), Q(63,100)),
                    (9, Q(60,242), Q(653,1000))]:
    assert k*u > (1+u)*(1/alpha+u)
trials = triples = harder = 0
a, k = 5, 9
for f in range(10, 60):
    d = f + 3
    for b in range(3*d, min(4*f, (f-1)**2-a+1)):
        b0 = b-k
        rows = max(0, d+3*f-b0)
        assert b0 >= max(2*d, 3*f)
        assert 2*rows <= min(3*f, 2*d)
        L, E = b+3, b+d
        r = 5*b-E
        for c in range(L*(r-1)//(E+1)+1, L*r//E+1):
            assert E < c < 4*(b-1)
            assert r == (5*b*c+L+c-1)//(L+c)
            triples += 1
            if k*f*L*(c-L) >= E*(c*L+f*(c-L)):
                continue
            harder += 1
            sigma = r*L-c*E
            for m in range(1, L):
                trials += 1
                x = ((r-c)*m-sigma-1)//(c-L+m)
                assert x < f
                if x >= 0:
                    assert k*m*(f-x) > (E-m-x)*(m+x)
assert (triples, harder, trials) == (3847, 120, 8243)
print("PASS", triples, harder, trials)
