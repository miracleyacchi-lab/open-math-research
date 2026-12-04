"""Unfolded 3-demand, antichain tests and numerical controls for the weighted sieve."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent/'joint-budgets-20261204'))
import verify_joint_grid as grid


@cache
def factor(n):
    if n in grid.factors:
        return grid.factors[n]
    assert n < 10**8
    m, f, q = n, {}, 2
    while q*q <= m:
        while m % q == 0:
            m //= q
            f[q] = f.get(q, 0) + 1
        q = 3 if q == 2 else q+2
    if m > 1:
        f[m] = 1
    return f


@cache
def defect(p):
    if p <= 5:
        return 0
    return int(p % 3 == 2) + sum(v*defect(q) for q, v in factor(p+1).items() if q > 5)


TARGETS = (3,5,7,11,13,17,19,23,29,31)
HOLES = (11,19,13,131,181,67,37,827,173,61)


@cache
def demand(p, target):
    if p <= 5:
        return 0
    return int((p+1)%target == 0) + sum(v*demand(q,target) for q,v in factor(p+1).items() if q>5)


def antichain_controls(blocks):
    n = prod(p**k for p,k in blocks.items())
    assert prod(p**k+1 for p,k in blocks.items()) == 2*n
    hubs = {p for p,t in blocks.items() if p <= 5 or t>1}
    ordinary = sorted(blocks.keys()-hubs)
    arrivals = Counter()
    for p in hubs:
        arrivals.update(factor(p**blocks[p]+1))
    remainder = blocks.get(3,0) - arrivals[3]
    remainder += sum((blocks[r]-arrivals[r])*defect(r) for r in hubs if r>5)
    assert remainder >= 0
    descendants = {}
    for p in ordinary:
        children = [q for q in factor(p+1) if q in ordinary]
        descendants[p] = set(children)
        for q in children:
            descendants[p] |= descendants[q]
        assert all(factor(p+1)[q] == 1 for q in children)
    count, largest = 0, 0
    for k in range(len(ordinary)+1):
        for a in combinations(ordinary,k):
            if any(descendants[p].intersection(a) for p in a):
                continue
            for target in TARGETS:
                credit = blocks.get(target,0)-arrivals[target]
                credit += sum((blocks[r]-arrivals[r])*demand(r,target) for r in hubs if r>5)
                assert sum(demand(p,target) for p in a) <= credit
            weight = sum(defect(p) for p in a)
            assert weight <= remainder
            largest = max(largest,weight)
            count += 1
    return n, count, largest, remainder


def unfolded(p, stops):
    if p<=5:
        return 0,0,Counter()
    if p in stops:
        return 0,0,Counter({p:1})
    f = factor(p+1)
    indicator, volume = int(p%3 == 2), f.get(3, 0)
    boundary = Counter()
    for q,v in f.items():
        if q>5:
            j,h,children = unfolded(q,stops)
            indicator += v*j
            volume += v*h
            for r,w in children.items():
                boundary[r] += v*w
    return indicator, volume, boundary


if __name__ == '__main__':
    grid.test_certificates()
    for target,hole in zip(TARGETS,HOLES):
        assert factor(hole) == {hole:1} and (hole+1)%target==0
        assert pow(2,hole-1,hole)==1
        assert all(pow(2,(hole-1)//q,hole)!=1 for q in factor(hole-1))
    print('prime targets / primitive-root holes', list(zip(TARGETS,HOLES)))
    known = ({2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},{2:6,3:1,5:1,7:1,13:1},
             {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1})
    for blocks in known:
        print('known N / antichains / largest demand / residual', *antichain_controls(blocks))
    checked = 0
    for p in range(7,20000,2):
        if any(p%q == 0 for q in range(3,isqrt(p)+1,2)): continue
        assert 6**defect(p) <= p-1 and defect(p)==demand(p,3)
        for stopped in (frozenset(),frozenset((7,11,17,37)),frozenset((13,19,23,29))):
            i,h,b = unfolded(p, stopped)
            assert i<=h and i+sum(v*defect(q) for q,v in b.items()) == defect(p)
            checked += 1
    print('unfolded prime/foreign-boundary tests', checked)
    for a,e in ((978,46),(1122,43)):
        u = grid.forest(2,a)|grid.forest(5,e)
        incoming = Counter(factor(2**a+1)); incoming.update(factor(5**e+1))
        for p in u: incoming.update(factor(p+1))
        high = max(defect(p) for p in u)
        print('non-solutions a/e/max unfolded demand/arrivals at 3',a,e,high,incoming[3])
        assert incoming[3] > 1 and high > 1
