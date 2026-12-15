#!/usr/bin/env python3
"""Scalar part of CHARGED_SCHUBERT. Four residuals need independent Gale certificates."""
from fractions import Fraction as Q

for k, u, alpha in [(7, Q(100,312), Q(565,1000)), (7, Q(100,332), Q(66,100)),
                    (6, Q(100,260), Q(565,1000))]:
    assert k > max(1+u+1/(alpha*u), (1+u)**2/u)
bad = set()
for a in range(5, 11):
    n = a-2
    triples = harder = candidates = survivors = 0
    for f in range(10, 100):
        d = f+n
        for b in range(2*d+max(a,6), 3*d):
            if a == 5:
                k = 7 if b >= 2*d+7 and 2*b >= 5*f+14 else 6
                if k == 7 and b-7 < 3*f:
                    e = 3*f-b+7
                    assert b-7 >= 2*d and e+(e+3) <= d
            else:
                k = n+3 if b >= 2*d+n+3 and 3*(d+2*f-b+n+3) <= 2*d else n+2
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
assert bad == {(5,32,89), (5,34,94), (6,34,123), (6,36,129)}
print("PASS. Require separate true rank certificates:", sorted(bad))
