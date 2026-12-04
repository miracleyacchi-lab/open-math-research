"""Exact compressed-path and self-return controls on the five known unitary perfect numbers."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "support-cuts-20261204"))
from verify_order_mass import KNOWN, factor


def subsets(values):
    values = list(values)
    for size in range(len(values) + 1):
        yield from combinations(values, size)


def verify(n):
    t = factor(n)
    rows = {p: factor(p**e+1) for p, e in t.items()}
    cols = Counter()
    for fac in rows.values():
        cols.update(fac)
    assert cols == Counter(factor(2*n))
    hubs = {p for p in t if p == 2 or t[p] >= 2}
    walks, deficits = 0, []
    for Q in sorted({2, 3, 5, 7, 11, 19, 31, 61, max(t)}):
        eligible = sorted(p for p in t if 2 < p <= Q)
        # Every subset at small thresholds; representative sparse/dense sets at larger Q.
        ds = list(subsets(eligible)) if len(eligible) <= 4 else [(), eligible[::2], eligible]
        for extra in ds:
            side = set(extra) | {2}
            for sources in subsets(hubs):
                endpoints = Counter()
                visited = set()
                reservoir_spend = Counter()
                for p in sources:
                    for root, multiplicity in rows[p].items():
                        if root <= Q:
                            continue
                        for _ in range(multiplicity):
                            z = root
                            paid = 1
                            while z != 1 and t[z] == 1:
                                outside = [q for q,e in rows[z].items() if q not in side
                                           for _ in range(e)]
                                if len(outside) >= 2:
                                    break
                                assert z not in visited
                                visited.add(z)
                                for q, e in rows[z].items():
                                    if q in side:
                                        reservoir_spend[q] += e
                                        paid *= q**e
                                z = outside[0] if outside else 1
                            assert root <= z*paid
                            if z != 1:
                                endpoints[z] += 1
                            walks += 1
                assert all(m <= t[q] for q, m in endpoints.items())
                assert all(m <= cols[q] for q, m in reservoir_spend.items())

    for b in sorted(hubs - {2}):
        observed = []
        exits = Counter()
        def grow(p, root=False, cut=None):
            res = 1
            if not root and cut is None:
                observed.append(p)
            for q, e in rows[p].items():
                if q in hubs:
                    if cut is None:
                        exits[q] += e
                    res *= 0 if q == b and cut is not None and e >= cut else q**e
                else:
                    assert e == 1
                    res *= grow(q, cut=cut)
            return res if root else res - 1
        assert grow(b,root=True) == b**t[b]+1
        assert len(observed) == len(set(observed))
        A = Fraction(b**t[b]+1, b**t[b]) * prod(Fraction(q+1, q) for q in observed)
        assert 1 < A < 2
        d = t[b] - exits[b]
        C = prod(q**v for q, v in exits.items() if q not in (2,b))
        h = exits[2]
        assert b**d * A == 2**h*C
        assert h >= 1+len(observed) and 2**len(observed) < b**d
        ws = sorted(rows[q].get(b, 0) for q in observed)
        for u in set(ws) - {0}:
            y = grow(b,root=True,cut=u)
            assert y % 2 == 0 and (y-1) % b**u == 0
            bound = 2*Fraction(3,2)**len(observed)*2**h*C*b**sum(w for w in ws if w < u)
            assert b**u <= abs(y-1) <= bound
            assert u < 3*d+sum(w for w in ws if w < u)
        assert 1 <= d and t[b] < 3*d*b**d
        deficits.append((b, t[b], exits[b], d, len(observed)))
    clusters = 0
    for selection in subsets(set(t) - {2}):
        if not selection:
            continue
        U = set(selection)
        E = prod(q**e for p in t if p not in U for q,e in rows[p].items() if q in U)
        O = prod(q**e for p in U for q,e in rows[p].items() if q not in U)
        powers = sorted(p**t[p] for p in U)
        blocks = len(U)
        assert gcd(E,O) == 1 and 2**blocks <= O < 2*E and E < O
        assert Fraction(O,E) == prod(Fraction(x+1,x) for x in powers)
        D = E
        for j, x in enumerate(powers):
            assert x <= 2*(blocks-j)*D
            assert x <= (3*blocks*E)**(2**j)
            D *= x+1
        assert prod(powers) <= (3*blocks*E)**(2**blocks-1)
        clusters += 1
    return walks, deficits, clusters


if __name__ == "__main__":
    for n in KNOWN:
        print(n, verify(n))
    print("compressed paths, stopping capacities, signed truncations and self-return deficits passed")

