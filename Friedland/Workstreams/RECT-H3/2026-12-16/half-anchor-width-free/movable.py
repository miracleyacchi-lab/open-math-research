#!/usr/bin/env python3
"""Scalar part of MOVABLE_COMPANION. Three residuals need independent Gale certificates."""
from fractions import Fraction as Q

assert 6 > max(1+Q(100,260)+1/(Q(565,1000)*Q(100,260)), (1+Q(100,260))**2/Q(100,260))
bad = set()
for a in range(5, 11):
    n = a-2
    triples = harder = candidates = survivors = 0
    for f in range(10, 100):
        d = f+n
        k = max(a, 6)
        for b in range(2*d, 2*d+k):
            assert b-k >= max(2*f, d)
            L, E = b+n, b+d
            r = a*b-E
            for c in range(L*(r-1)//(E+1)+1, L*r//E+1):
                assert E < c < (a-1)*(b-1)
                assert r == (a*b*c+L+c-1)//(L+c)
                triples += 1
                if (k*L-E)*f*(c-L) >= L*L*c and k*f*L >= E*E:
                    continue
                harder += 1
                sigma = r*L-c*E
                for w in range(1, L):
                    low = max(1, f-((r-c)*(L-w)-sigma-1)//(c-w))
                    for s in range(low, f+1):
                        candidates += 1
                        p = w+s
                        if k*(L-w)*s+max(0, 1+r*w-c*p) <= p*(E-p):
                            survivors += 1
                            bad.add((a,b,c))
    print(a, triples, harder, candidates, survivors)
assert bad == {(5,30,82), (5,35,95), (6,32,114)}
print("PASS. Require separate true rank certificates:", sorted(bad))
