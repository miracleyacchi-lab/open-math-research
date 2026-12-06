"""Exact finite checks of the identities used by the source-boundary proof.

The asymptotic theorem is a paper proof using Grieve--Wang.  These controls
are not a proof of that theorem and none satisfies the target H2 (e >= 41).
Only standard-library integer arithmetic and Fraction are used.
"""
from fractions import Fraction
from itertools import combinations
from math import prod
import hashlib
import json
from pathlib import Path


def factor(n):
    out = {}
    q = 2
    while q * q <= n:
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
        q = 3 if q == 2 else q + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def abundance(s):
    return prod((Fraction(p + 1, p) for p in s), start=Fraction(1))


def make_source(base, exponent):
    sf = factor(base ** exponent + 1)
    roots = sorted(p for p in sf if p not in (2, 5))
    assert all(sf[p] == 1 for p in roots)
    seen, parent, children, charges = set(), {}, {}, {}
    pending = [(p, None) for p in roots]
    while pending:
        p, ancestor = pending.pop()
        assert p not in seen, (base, exponent, "ordinary supply collision", p)
        assert factor(p) == {p: 1}
        seen.add(p)
        parent[p] = ancestor
        row = factor(p + 1)
        kids = sorted(q for q in row if q not in (2, 5))
        assert all(row[q] == 1 and q < p for q in kids)
        children[p] = kids
        charges[p] = (row.get(2, 0), row.get(5, 0))
        pending.extend((q, p) for q in kids)
    return {"roots": roots, "vertices": seen, "parent": parent,
            "children": children, "charges": charges}


def all_cuts(d):
    vs = sorted(d["vertices"])
    for size in range(len(vs) + 1):
        for items in combinations(vs, size):
            u = set(items)
            if all(d["parent"][p] is None or d["parent"][p] in u for p in u):
                yield u


def check_cut(base, exponent, d, u):
    qsource = base ** exponent + 1
    boundary = {q for p in u for q in d["children"][p] if q not in u}
    roots = set(d["roots"]) & u
    pi = prod(boundary)
    h = sum(d["charges"][p][0] for p in u)
    w = sum(d["charges"][p][1] for p in u)
    fu = abundance(u)
    assert prod(roots) * fu == (2 ** h) * (5 ** w) * pi
    assert pi <= prod(roots) <= qsource
    loss = fu - 1
    if u:
        assert all(loss >= Fraction(1, p) for p in u)
    small = bool(u) and loss * loss * qsource < 1
    path_count = 0
    if u and len(roots) == 1 and all(len(set(d["children"][p]) & u) <= 1 for p in u):
        top = next(iter(roots))
        top_to_bottom = [top]
        while set(d["children"][top_to_bottom[-1]]) & u:
            top_to_bottom.append(next(iter(set(d["children"][top_to_bottom[-1]]) & u)))
        assert set(top_to_bottom) == u
        path = list(reversed(top_to_bottom))
        bottom = path[0]
        row = factor(bottom + 1)
        smooth = 2 ** row.get(2, 0) * 5 ** row.get(5, 0)
        b = prod(d["children"][bottom])
        assert smooth * b == bottom + 1
        g, intercept = 1, 1
        attached_above = 1
        for low, high in zip(path, path[1:]):
            multiplier = (high + 1) // low
            assert multiplier >= 2 and high + 1 == multiplier * low
            g, intercept = multiplier * g, multiplier * intercept + 1
            attached_above *= prod(q for q in d["children"][high] if q != low)
        assert top == smooth * g * b - intercept
        assert 0 < intercept <= 2 * g - 1
        assert top - 1 >= g * (bottom - 1)
        c0 = qsource // top
        assert c0 * top == qsource
        remainder = 1 + c0 * intercept
        assert c0 * smooth * g * b == base ** exponent + remainder
        assert pi == b * attached_above
        assert attached_above <= g
        path_count = 1
    if small:
        assert path_count == 1
    return int(small), path_count


def main():
    fixtures = []
    counts = {"exact_balances": 0, "source_forests": 0, "ancestor_closed_cuts": 0,
              "nonempty_cuts": 0, "path_cuts": 0, "small_loss_path_checks": 0,
              "h2_witnesses": 0}
    for a, e in [(2, 1), (6, 1), (18, 4)]:
        d2, d5 = make_source(2, a), make_source(5, e)
        assert not (d2["vertices"] & d5["vertices"])
        p = d2["vertices"] | d5["vertices"]
        assert (2 ** a + 1) * (5 ** e + 1) * prod(q + 1 for q in p) == 2 ** (a + 1) * 5 ** e * prod(p)
        assert sum(factor(q + 1).get(2, 0) for q in p) == a
        c = factor(2 ** a + 1).get(5, 0)
        assert c + sum(factor(q + 1).get(5, 0) for q in p) == e
        counts["exact_balances"] += 1
        assert e < 41
        for base, exponent, d in [(2, a, d2), (5, e, d5)]:
            counts["source_forests"] += 1
            for u in all_cuts(d):
                sm, pa = check_cut(base, exponent, d, u)
                counts["ancestor_closed_cuts"] += 1
                counts["nonempty_cuts"] += bool(u)
                counts["path_cuts"] += pa
                counts["small_loss_path_checks"] += sm
        fixtures.append({"a": a, "e": e, "ordinary_primes": sorted(p), "c": c,
                         "n": 2 ** a * 5 ** e * prod(p)})
    # Direct affine recurrence checks over all short multiplier words.
    words = [[]]
    for length in range(1, 6):
        words += [[a, *tail] for a in range(2, 7)
                  for tail in words[:] if len(tail) == length - 1]
    for word in words:
        g, d, p0, p = 1, 1, 17, 17
        for mul in word:
            g, d, p = mul * g, mul * d + 1, mul * p - 1
        assert p == (p0 + 1) * g - d
        assert d <= 2 * g - 1
        assert p - 1 >= g * (p0 - 1)
    result = {"status": "PASS", "counts": counts, "exact_controls": fixtures,
              "synthetic_multiplier_words": len(words),
              "synthetic_scope": "integer recurrence only; no primality or H2 assertion",
              "analytic_theorem_computationally_verified": False,
              "lean_verified": False,
              "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
