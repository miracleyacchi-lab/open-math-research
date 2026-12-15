#!/usr/bin/env python3
"""Exact checks for changed long-selection constants and the hierarchical packet base."""
from fractions import Fraction as F
from math import comb, factorial
from itertools import permutations
# Analytic endpoint comparisons in NO_DIM_GATE (not a substitute for its proof).
assert comb(33,20) > 300**2*8**3
assert 28**20 > factorial(20)*300**2*8**3
assert F(21)*F("2.026")*2/(F(".99")*300) < F(".31")
assert F("1.02")*F("1.1")/45 < F(".16")**2
assert F("1.02")/(300*F(".1")) == F(".034")
assert F(".99")-2*F(".67")/300 > F(".985")
assert F("1.576")>2*F(".67")
assert F(".45")*(1-2*F(".31"))==F(".171")
assert F("2.57")*F(".31")/300+F(".0676")<F(".171")
assert F(".15")*300/(2*300-2)<F(".076")
assert F("4.43")*F(".15")+F(1,300)<F(".67")
assert F("4.43")/9+F(1,300)<F(".52")
# Exhaustive base enumeration; only the finite n=6 input of the cut induction.
S={1:{(0,0,0,0)}}
for n in range(2,7):
    S[n]=set()
    for i in range(1,n):
        j=n-i
        for u in S[i]:
            for v in S[j]:
                for x in set(permutations(u)):
                    for y in set(permutations(v)):
                        for k in range(4):
                            S[n].add(tuple(sorted(x[l]+y[l]+(i*j if l==k else 0) for l in range(4))))
assert [len(S[n]) for n in range(1,7)]==[1,1,2,6,17,50]
needs={(a,b,14-a-b) for a in range(15) for b in range(a,15) if 14-a-b>=b}
assert all(tuple(sorted((1,*abc))) in S[6] for abc in needs)
print(f"12 rational endpoint checks; all {len(needs)} packet base size triples.")
