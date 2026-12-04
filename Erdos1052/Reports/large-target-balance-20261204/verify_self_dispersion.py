"""Integer checks for the ancestor-product and charge dispersion inequalities."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "support-cuts-20261204"))
from verify_order_mass import KNOWN, factor, phi


def test_source(b,t,stops,exact):
    rows = {}
    parent = {}
    def descend(label, value):
        for q,e in factor(value).items():
            if q in stops:
                continue
            assert e == 1 and q not in parent
            parent[q] = label
            rows[q] = factor(q+1)
            descend(q, q+1)
    descend(None, b**t+1)
    all_abundance = Fraction(b**t+1,b**t)*prod(Fraction(q+1,q) for q in rows)
    charges = {p:rows[p].get(b,0) for p in rows if b in rows[p]}
    if all_abundance > 2 or sum(charges.values()) > t+(b==2):
        assert not exact
        return 0
    count = 0
    for k in range(1,len(charges)+1):
        for chosen in combinations(charges,k):
            w = sum(charges[p] for p in chosen)
            u = min(charges[p] for p in chosen)
            J = b**w
            active = set()
            for p in chosen:
                while p is not None and p not in active:
                    active.add(p)
                    p = parent[p]
            G = (b**t+1)*prod(Fraction(p+1,p) for p in active)
            assert G.denominator == 1 and G % J == 0
            assert 4*(G-(b**t+1)) >= J
            assert J < 16*(b**t+1)*sum(Fraction(1,p-1) for p in chosen)
            assert b**(w+u) <= 64*k*b**t
            assert b<=64*k or w+u<=t
            endpoint = (64*k*b**t)**(2**k-1)
            assert b**(2**k*w) <= endpoint
            if b>2:
                assert 2*max(charges[p] for p in chosen) <= t
                for p in chosen:
                    w = charges[p]
                    assert 4*w <= t + phi(2*t)
                    B, A = b**w, b**(t-2*w)
                    side = (p+1)//(2*B)
                    child = p
                    alpha, beta = 1, 0
                    while parent[child] is not None:
                        above = parent[child]
                        multiplier = (above+1)//child
                        alpha, beta = multiplier*alpha, multiplier*beta+1
                        child = above
                    C = (b**t+1)//child
                    m, rem = divmod(C*(alpha+beta)+1,B)
                    assert rem == 0
                    assert C*((2*side*m-A)*alpha-A*beta) == m*m+A
                    if 2*w == t:
                        assert w==1 and C==2 and alpha-beta==1
                        assert (b+1) & b == 0 and p==2*b-1
            elif t>=3:
                assert 2*max(charges[p] for p in chosen) <= t+1
            count += 1
    return count


def synthetic_stops(b,t):
    incoming = Counter()
    explored = set()
    def expand(v):
        for q,e in factor(v).items():
            if q in (2,b):
                continue
            incoming[q] += e
            if q not in explored:
                explored.add(q)
                expand(q+1)
    expand(b**t+1)
    return {2,b} | {q for q,e in incoming.items() if e>1}


if __name__ == '__main__':
    for n in KNOWN:
        f = factor(n)
        assert prod(p**t+1 for p,t in f.items()) == 2*n
        hubs = {2} | {p for p,t in f.items() if t>1}
        total = sum(test_source(b,f[b],hubs,True) for b in sorted(hubs))
        print('known N, checked subsets', n,total)
    total = rows = 0
    for b in (2,3,5,7,11,13,17,19,23):
        t = 1
        while b**t < 10**12:
            total += test_source(b,t,synthetic_stops(b,t),False)
            rows += 1
            t += 1
    print('one-source configurations, admissible nonempty subset tests',rows,total)

