#!/usr/bin/env python3
"""Exact scalar replay for SHARED_SPINE.md. No sampled tangent ranks."""
from fractions import Fraction as Q

for milli, n, f, t in [(759, 5, 12, 2), (759, 6, 10, 2),
                        (838, 9, 11, 1), (838, 10, 10, 1)]:
    u = Q(f, max((t + 1) * (f + 2 * n), (t + 2) * (f + n)))
    assert n*t*u > (1 + u)*(Q(1000, milli) + u)
    print("corner PASS", milli, n, f, t, u)

for a, f, factor, count, tested in [(7, 10, 3, 142, 585),
                                     (7, 11, 3, 223, 0),
                                     (11, 10, 2, 226, 392)]:
    n, d = a - 2, f + a - 2
    triples = trials = 0
    remaining = []
    for b in range(factor*d, (f-1)**2 - a + 1):
        L, E = b + n, b + d
        r = a*b - E
        t = min(b//(d+n), b//d - 1)
        k = max(n*t, b - max((t+1)*d, d+(t+1)*f))
        tmax = (k+n-1)//n
        assert t >= 1 and b-k >= max(d*tmax, d+f*tmax)
        for c in range(L*(r-1)//(E+1) + 1, L*r//E + 1):
            assert E < c < (a-1)*(b-1)
            assert r == (a*b*c + L+c-1)//(L+c)
            triples += 1
            if k*f*L*(c-L) >= E*(c*L+f*(c-L)):
                continue
            remaining.append((b, c))
            sigma = r*L - c*E
            for m in range(1, L):
                trials += 1
                x = ((r-c)*m - sigma - 1)//(c-L+m)
                assert x < f
                if x >= 0:
                    assert k*m*(f-x) > (E-m-x)*(m+x)
    assert (triples, trials) == (count, tested)
    print("integer PASS", a, f, triples, trials, remaining)
