"""All paths and off-path vertices, with certified source factorizations."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'supply-and-anchors-20261204'))
import verify_supply as prior


@cache
def factor(n):
    f = prior.factors.get(n)
    if f is None:
        assert n < 10**8, n
        return dict(prior.trial(n))
    assert prod(p**v for p, v in f.items()) == n
    assert all(v > 0 and prior.prime(p) for p, v in f.items())
    return f


def val(n, p):
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


@cache
def test_source(q, s):
    y = q**s + 1
    top = factor(y)
    roots = sorted(top.keys() - {2, 5})
    seen = set()
    frontier = set(roots)
    while frontier:
        p = frontier.pop()
        if p in seen:
            continue
        seen.add(p)
        frontier.update(factor(p+1).keys() - {2, 5} - seen)
    incoming = Counter(top)
    for p in seen:
        incoming.update(factor(p+1))
    excess = sum(incoming[p]-1 for p in seen)
    counts = [0, 0]
    charges = {c: 0 for c in roots}

    def visit(path, steps, K, T):
        p = path[-1]
        assert y == K*p-T and 0 <= T < K
        h, w = val(p+1, 2), val(p+1, 5)
        J = (p+1) // (2**h * 5**w)
        if q == 2 and s >= 7:
            assert 2*h+1 <= s
            assert 2**(2*h-1) * 5**w * J < 2**s or p == y
        if q == 5 and w:
            assert 2*w+1 <= s
            assert 2**(h-1) * 5**(2*w) * J <= 5**s
            charges[path[0]] = max(charges[path[0]], w)
        counts[0] += 1
        u = val(p+1, q)
        if (q == 5 and u) or (q == 2 and s >= 7 and u >= 3):
            counts[1] += 1
            d, x, S = s-2*u, q**u, (p+1)//q**u
            t = q**d
            Q, rem = divmod(K+T+1, x)
            assert rem == 0 and S*K == t*x+Q
            assert (S*Q-t)*K-t*T == Q**2+t
            limit = (2 if q == 5 else 9)*t**2
            assert all(m < limit for m in steps)
            assert all(other < limit for other in seen.difference(path))
            ordinary = Counter()
            for m in steps:
                for label in seen:
                    ordinary[label] += val(m, label)
            assert all(n <= incoming[label] for label, n in ordinary.items())
            assert sum(max(0,n-1) for n in ordinary.values()) <= excess
            partial, intercept = steps[0], 0
            for m in steps[1:]:
                intercept += partial
                partial *= m
                assert (Q**2+t*(intercept+1)) % partial == 0
            if q == 5:
                for other in seen - {p}:
                    assert 4*w + val(other+1,5) <= 2*s-1
                H = sum(val(label+1,2) for label in seen)
                W = sum(val(label+1,5) for label in seen)
                delta = s-W
                assert W <= w+(H-1)*(2*d-1)
                assert 2**H < 2*5**delta
                for j in range(3, s+1, 2):
                    if s%j == 0:
                        assert s//j <= 2*d
        for child in sorted(factor(p+1).keys() - {2, 5}):
            m = (p+1)//child
            visit(path + (child,), steps + (m,), K*m, T+K)

    for c in roots:
        visit((c,), (y//c,), y//c, 0)

    if q == 5:
        high = [charges[c] for c in roots for _ in range(top[c]) if charges[c]]
        for r in range(1,len(high)+1):
            for selected in combinations(high,r):
                # Cross-multiply before rounding the logarithm.
                assert 5**(4*sum(selected)) <= 5**((r+1)*s)*2**(r-1)
    return len(seen), excess, counts[0], counts[1], max((val(p+1,q) for p in seen),default=0)


def main():
    known = [{2:1,3:1}, {2:2,3:1,5:1}, {2:1,3:2,5:1},
             {2:6,3:1,5:1,7:1,13:1},
             {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]
    for f in known:
        n = prod(p**u for p,u in f.items())
        assert prod(p**u+1 for p,u in f.items()) == 2*n
        model = 5 in f and all(u == 1 for p,u in f.items() if p not in (2,5))
        summaries = [test_source(q,f[q]) for q in (2,5) if q in f]
        print('known', n, 'exact-FiveSupport', model, 'source-summaries', summaries)

    print('1122,43 source-summaries', test_source(2,1122), test_source(5,43))
    b2,b5,labels,excess,*_ = prior.closure(1122,43)
    assert (b2,b5,labels,excess) == (320,57,175,238)
    print('1122,43 B2 B5 vertices excess',b2,b5,labels,excess,'exact',False)
    for q, upper in [(2,32),(5,20)]:
        rows=[test_source(q,s) for s in range(1,upper+1)]
        print(q,'all small source exponents',upper,'paths',sum(row[2] for row in rows),
              'paths testing determinant',sum(row[3] for row in rows))


if __name__ == '__main__':
    main()
