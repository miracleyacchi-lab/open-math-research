"""Verify the closure identities, arbitrary supplier multiplicities and matching bound."""
import json
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt, prod
from pathlib import Path

data = Path(__file__).parents[1] / "global-budget-20261204" / "pseudoforest_factors.json"
factors = {int(n): {int(p): v for p, v in fs.items()}
           for n, fs in json.loads(data.read_text())["factor"].items()}
for n, fs in factors.items():
    assert prod(p**v for p, v in fs.items()) == n


def closure(a, e, mode):
    initial = [2**a + 1, 5**e + 1]
    counts = Counter()
    for n in initial:
        counts.update(factors[n])
    expanded = set()
    while pending := sorted(counts.keys() - {2, 5} - expanded):
        batch = pending if mode == "breadth" else pending[:1] if mode == "min" else pending[-1:]
        for p in batch:
            counts.update(factors[p + 1])
            expanded.add(p)
    return expanded, counts


def assignments(adj):
    matched = {}

    def augment(p, seen):
        for child in adj[p]:
            if child in seen:
                continue
            seen.add(child)
            if child not in matched or augment(matched[child], seen):
                matched[child] = p
                return True
        return False

    for p in adj:
        augment(p, set())
    target = {p: child for child, p in matched.items()}
    for p in adj:
        target.setdefault(p, adj[p][0])
    assert len(set(target.values())) == len(matched)
    return target


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def leaf_constant():
    leaves = sorted(v for h in range(1, 8) for w in range(4)
                    if (v := 2**h * 5**w - 1) not in (2, 5) and is_prime(v))
    assert leaves == [3, 7, 19, 31, 79, 127, 199, 499, 1999]
    finite = Fraction(8, 5) * prod(Fraction(p+1, p-1) for p in leaves if p != 3)
    tail = Fraction(256, 127) * (Fraction(5, 512) + Fraction(1, 500))
    assert finite/(1-tail) == Fraction(416153600000000000, 151918221880626201)
    assert finite/(1-tail) < Fraction(11, 4)


def evaluate(a, e):
    vertices, counts = closure(a, e, "breadth")
    for mode in ("min", "max"):
        assert closure(a, e, mode) == (vertices, counts)
    adj = {p: sorted(factors[p + 1].keys() - {2, 5}) for p in vertices}
    incoming = {q: [p for p in vertices if q in adj[p]] for q in vertices}
    target = assignments({p: children for p, children in adj.items() if children})
    upper = {}
    starts = set(vertices)
    for p in sorted(target):
        if target[p] not in upper:
            upper[target[p]] = p
            starts.remove(p)
    extras = sorted(p for p in starts if adj[p])
    excess = sum(counts[q] - 1 for q in vertices)
    collision = prod(q**(counts[q] - 1) for q in vertices)
    assert len(extras) <= excess
    assert all(p >= 17+2*j for j, p in enumerate(extras))
    F = prod((Fraction(p + 1, p) for p in vertices), start=Fraction(1))
    assert F < Fraction(11, 4) * (1 + Fraction(len(extras), 8))
    assert F < Fraction(11, 4) * prod(Fraction(p+1,p-1) for p in extras)
    chained = set()
    for p in starts:
        path = []
        q = p
        while True:
            assert q not in chained
            chained.add(q)
            path.append(q)
            if q not in upper:
                break
            q = upper[q]
        assert prod(Fraction(q+1,q) for q in path) <= (
            Fraction(8, 5) if p == 3 else Fraction(p+1, p-1))
    assert chained == vertices
    source = Fraction(2**a + 1, 2**(a+1)) * Fraction(5**e + 1, 5**e)
    assert collision/(source*F) == Fraction(2)**(a+1-counts[2]) * Fraction(5)**(e-counts[5])
    includes_three = [q for q, parents in incoming.items() if len(parents) >= 3]
    return includes_three, incoming, counts, excess, len(extras)


def forest_relaxation():
    vertices = {3, 7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157, 199,
                313, 397, 487, 499, 823, 997, 1249, 1279, 1459, 1993,
                1999, 2503, 2539, 2557, 2917, 4999}
    received = Counter()
    for p in vertices:
        assert all(p % d for d in range(2, isqrt(p) + 1))
        assert p == 3 or p % 6 == 1
        residue = p + 1
        for d in (2, 5):
            while residue % d == 0:
                residue //= d
        for q in vertices:
            while residue % q == 0:
                received[q] += 1
                residue //= q
        assert residue == 1
    assert max(received.values()) == 1 and received[3] == 0
    assert 1999 not in received and pow(2, 999, 1999) == pow(5, 999, 1999) == 1
    abundance = prod(Fraction(p + 1, p) for p in vertices)
    assert abundance == Fraction(1125899906842624000000000000000000000,
                                 562855524995554946869694753048303451)
    assert abundance > 2


if __name__ == "__main__":
    forest_relaxation()
    leaf_constant()
    triple_rows = nonthree_rows = 0
    for a, e in product(range(1, 33), range(1, 21)):
        hit, _, _, _, _ = evaluate(a, e)
        triple_rows += bool(hit)
        nonthree_rows += any(q > 3 for q in hit)
    assert (triple_rows, nonthree_rows) == (492, 94)
    _, incoming, counts, E, K = evaluate(4, 7)
    assert sorted(incoming[3]) == [17, 29, 449] and counts[3] == 6
    assert (E, K) == (5, 2) and (counts[2], counts[5]) == (6, 3)
    _, incoming, _, _, _ = evaluate(10, 6)
    assert sorted(incoming[7]) == [13, 41, 601]
    _, incoming, counts, _, _ = evaluate(134, 43)
    assert len(incoming[3]) == 16 and counts[3] == 24
    wall = 146361946186458562560000
    five_sources = [(p, factors[p**t+1][5]) for p, t in factors[wall].items()
                    if 5 in factors[p**t+1]]
    assert sorted(five_sources) == [(2, 1), (19, 1), (79, 1), (109, 1)]
    print("640 closures, breadth/minimum/maximum orders; triples of ordinary suppliers on",
          triple_rows, "rows,", nonthree_rows, "with a target >3")
    print("WALL_MULTIPLICITIES_AND_MATCHING_DEFICIT_PASS")
