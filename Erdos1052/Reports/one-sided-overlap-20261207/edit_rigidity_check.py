"""Exact controls for the one-sided estimate and fixed-e cut defects.

Three known exact E balances, all with e < 41, are controls only.
No asymptotic theorem, finiteness claim, or H2 witness is checked by this script.
"""
from fractions import Fraction
from math import prod
from pathlib import Path
import hashlib
import json


def factor(n):
    answer = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            answer[p] = answer.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        answer[n] = answer.get(n, 0) + 1
    return answer


def source(base, exponent):
    source_factors = factor(base ** exponent + 1)
    todo = [(p, None) for p in source_factors if p not in (2, 5)]
    assert all(source_factors[p] == 1 for p, _ in todo)
    vertices, parent = set(), {}
    while todo:
        p, ancestor = todo.pop()
        assert p not in vertices
        vertices.add(p)
        parent[p] = ancestor
        fs = factor(p + 1)
        for q in fs:
            if q not in (2, 5):
                assert fs[q] == 1 and q < p
                todo.append((q, p))
    return vertices, parent


def f(vertices):
    return prod((Fraction(p + 1, p) for p in vertices), start=Fraction(1))


def h(vertices):
    return sum(factor(p + 1).get(2, 0) for p in vertices)


def w(vertices):
    return sum(factor(p + 1).get(5, 0) for p in vertices)


def build(a, e):
    d2, par2 = source(2, a)
    d5, par5 = source(5, e)
    assert not d2 & d5
    p = d2 | d5
    assert (2 ** a + 1) * (5 ** e + 1) * prod(q + 1 for q in p) == 2 ** (a + 1) * 5 ** e * prod(p)
    assert a == h(p)
    c = factor(2 ** a + 1).get(5, 0)
    assert e == c + w(p)
    assert e < 41
    return dict(a=a, e=e, p=p, d2=d2, d5=d5, par2=par2,
                x=c + w(d2), y=h(d5))


def main():
    controls = [build(2, 1), build(6, 1), build(18, 4)]
    counts = dict(exact_balances=3, ordered_pairs=0,
                  global_ratio_identities=0, one_sided_bounds=0,
                  coloured_bounds=0, fixed_e_pairs=0,
                  fixed_e_shift_identities=0, h2_witnesses=0)
    for old in controls:
        for new in controls:
            counts["ordered_pairs"] += 1
            lost = old["p"] - new["p"]
            gained = new["p"] - old["p"]
            old_excess, new_excess = f(lost) - 1, f(gained) - 1
            a, e, ap, ep = old["a"], old["e"], new["a"], new["e"]
            ratio = ((1 + Fraction(1, 2 ** a)) * (1 + Fraction(1, 5 ** e)) /
                     ((1 + Fraction(1, 2 ** ap)) * (1 + Fraction(1, 5 ** ep))))
            assert f(gained) / f(lost) == ratio
            counts["global_ratio_identities"] += 1
            lo, hi = min(2 ** a, 5 ** e, 2 ** ap, 5 ** ep), max(2 ** a, 5 ** e, 2 ** ap, 5 ** ep)
            assert new_excess <= 4 * old_excess + Fraction(3, lo)
            bound = 4 * Fraction(hi, lo) * (1 + lo * old_excess)
            edits = [(2 ** a, old["d2"] - new["p"]),
                     (5 ** e, old["d5"] - new["p"]),
                     (2 ** ap, new["d2"] - old["p"]),
                     (5 ** ep, new["d5"] - old["p"])]
            for power, vertices in edits:
                assert 1 + power * (f(vertices) - 1) <= bound
                counts["coloured_bounds"] += 1
            counts["one_sided_bounds"] += 1
            if e == ep:
                counts["fixed_e_pairs"] += 1
                assert old["d5"] == new["d5"]
                assert old["x"] == new["x"] and old["y"] == new["y"]
                common = old["d2"] & new["d2"]
                roots = {p for p in common if old["par2"][p] not in common}
                assert roots == {p for p in common if new["par2"][p] not in common}
                degree = old["y"] + h(common)
                cross = old["x"] - w(common)
                defect = 5 ** cross * prod(roots) - 2 ** degree
                assert defect > 0 and defect % 2 == 1
                for endpoint in (old, new):
                    exponent = endpoint["a"]
                    u = endpoint["d2"] - common
                    shifted = 1 + (2 ** exponent + 1) * (f(u) - 1)
                    assert shifted.denominator == 1
                    assert shifted == 2 ** (exponent - degree) * defect
                    counts["fixed_e_shift_identities"] += 1
    result = dict(status="PASS", counts=counts,
                  controls=[{"a": c["a"], "e": c["e"], "ordinary_primes": sorted(c["p"])} for c in controls],
                  analytic_or_uniform_theorem_verified_by_computation=False,
                  original_H2_solved=False, lean_verified=False,
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
