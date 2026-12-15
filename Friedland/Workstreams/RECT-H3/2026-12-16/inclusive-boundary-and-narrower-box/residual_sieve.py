#!/usr/bin/env python3
"""Exact membership in a documented union of proved H3 regions.

NO CERTIFIED GATE means this catalogue is inconclusive, not a counterexample.
No loop over b or c is needed for an individual triple.
"""
import argparse
from math import gcd

FIRST_CUTOFF = 10_000

def classify(a,b,c):
    if not 4 <= a <= b < c <= (a-1)*(b-1):
        raise ValueError("not a permitted inclusive rectangular format")
    L = a+b-2
    R = (a*b*c+L+c-1)//(L+c)
    E = a*b-R
    h, t, d = E-L, c-L, E-b
    gates = []
    def add(ok, name):
        if ok:
            gates.append(name)
    add(c == (a-1)*(b-1), "inclusive upper boundary")
    add(a == 4, "complete four-row proof")
    add(c <= L, "short-third or diagonal")
    add(a >= FIRST_CUTOFF, "explicit first-axis cutoff")
    add(a >= 5 and b >= (100*a)**12, "explicit outer width")
    if c == (a-1)*(b-1):
        return (L,R,E,gates)
    add(h <= 9, "normal dimensions zero through nine")
    add(h >= 9 and a+b >= h*h-2*h+2, "normal axis-sum gate")
    add(a**3 >= 700*b*b and a*a >= 3120*b, "quadratic aspect")
    # Canonical index via monotone binary search, even for large a.
    lo, hi = 1, a
    while hi-lo > 1:
        x = (hi+lo)//2
        if x*(L-x+1) <= E:
            lo = x
        else:
            hi = x
    add(E <= lo*L, "canonical nonnegative budget including equality")
    add(R % a == 0, "divisible owner count")
    add(a % 2 == 0 and R % (a//2) == 0, "even cyclic divisibility")
    add(t>0 and c//gcd(R,c) <= 4, "small reduced denominator")
    add(t>0 and E == 2*b, "two-b layer")
    add(t>0 and (2*b>(a*t-1)*(2*a-4+t)
                 or (R==(a*(2*b+t)+3)//4 and b>=3*t+8)), "four consecutive owners")
    add(a>=200000 and t>0 and b>=100000*(a+t), "all-gap near-diagonal sector")
    add(a>=5 and t>0 and b>=a*(100000*a*a+2*a)**2+1000*a*a+100
        and 10**6*a**4*t<=b, "G70 unit transport")
    add(a>=5 and t>0 and h>=a-2 and E//a>=4*a and b-(a-1)*h>=2,
        "upper Gale transfer with exact edge cutoff")
    add(a>=5 and t>0 and b>=4*a*a and c>=(a-2)*b+1, "effective high-ratio sector")
    add(a>=5 and t>0 and h>=(a-1)**2 and b-(a-1)*h in (0,1),
        "upper return-transfer plateau")
    add(a>=5 and t>0 and b>=max(4*a*a,(a-1)**3+1) and c>=(a-2)*b-1,
        "effective high-ratio strip including two boundary offsets")
    add(a>=5 and t>0 and 250*d<=19*b, "full multibatch or small-axis upper gate")
    return (L,R,E,gates)

if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("triple",nargs=3,type=int,metavar="DIM")
    x=p.parse_args()
    try:
        L,R,E,gates=classify(*x.triple)
    except ValueError as exc:
        p.error(str(exc))
    print(f"L={L}; R={R}; E={E}")
    print("\n".join(gates) or "NO CERTIFIED GATE IN THIS CATALOGUE")
