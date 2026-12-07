"""Exact local checks for polynomial signatures; no H2 search or witness.

Uses only the standard library. Every listed label is proved prime by trial
division through its integer square root. Bivariate recursions, shifted jets,
and ordinary supply are checked independently of any symbolic algebra package.
"""

from fractions import Fraction
from math import comb, isqrt, prod
import json


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def mul(a, b):
    out = {}
    for (i, j), x in a.items():
        for (k, l), y in b.items():
            key = (i + k, j + l)
            out[key] = out.get(key, 0) + x * y
    return {key: value for key, value in out.items() if value}


def evaluate(p, z, u):
    return sum(c * z**i * u**j for (i, j), c in p.items())


def jet(p, k):
    out = {}
    for (i, j), c in p.items():
        if i >= k:
            out[j] = out.get(j, 0) + c * comb(i, k)
    return {j: c for j, c in out.items() if c}


def eval_u(p, u):
    return sum(c * u**j for j, c in p.items())


def check(name, rows, root):
    labels = set(rows)
    assert all(prime(p) for p in labels)
    supply = {p: 0 for p in labels}
    polys = {}
    supports = {}
    for p in sorted(labels):
        h, w, children = rows[p]
        assert h >= 1 and w >= 0
        assert len(children) == len(set(children))
        assert p + 1 == 2**h * 5**w * prod(children)
        poly = {(h, w): 1}
        support = {p}
        for q in children:
            assert q < p and q in polys
            supply[q] += 1
            assert not support.intersection(supports[q])
            support.update(supports[q])
            poly = mul(poly, polys[q])
        poly[(0, 0)] = poly.get((0, 0), 0) - 1
        polys[p] = {key: value for key, value in poly.items() if value}
        supports[p] = support
        assert evaluate(polys[p], 2, 5) == p
    assert supports[root] == labels
    assert supply[root] == 0
    assert all(supply[p] == 1 for p in labels - {root})
    p = polys[root]
    degree = max(i for i, _ in p)
    kappa = next(k for k in range(degree + 1) if jet(p, k))
    k = next(k for k in range(degree + 1) if eval_u(jet(p, k), 5))
    H = sum(row[0] for row in rows.values())
    W = sum(row[1] for row in rows.values())
    assert degree == H
    assert 2**H * 5**W == root * prod(Fraction(q + 1, q) for q in labels)
    epsilon = Fraction(2 * sum(i * c * 2**(i - 1) * 5**j
                                for (i, j), c in p.items() if i), root) - H
    return {
        "name": name,
        "root": root,
        "labels": sorted(labels),
        "rows": [{"p": q, "h": rows[q][0], "w": rows[q][1],
                  "children": list(rows[q][2])} for q in sorted(labels)],
        "bivariate_terms": [{"z_degree": i, "u_degree": j, "coefficient": c}
                            for (i, j), c in sorted(p.items())],
        "H": H, "W": W,
        "bivariate_multiplicity_kappa": kappa,
        "specialized_multiplicity_k": k,
        "jets_at_z_one": {str(t): {str(j): c for j, c in sorted(jet(p, t).items())}
                            for t in range(3)},
        "specialized_derivatives": [eval_u(jet(p, 0), 5),
                                    eval_u(jet(p, 1), 5),
                                    2 * eval_u(jet(p, 2), 5)],
        "at_minus_one": evaluate(p, -1, 5),
        "abundance": str(Fraction(2**H * 5**W, root)),
        "epsilon_at_two": str(epsilon),
        "core_epsilon_at_two": str(epsilon - k),
        "all_primes_trial_division": True,
        "complete_rows_unique_supply": True,
    }


pure = check("pure_double_root", {
    3: (2, 0, ()), 7: (3, 0, ()), 11: (2, 0, (3,)),
    31: (5, 0, ()), 433: (1, 0, (7, 31)),
    19051: (2, 0, (11, 433)),
}, 19051)
assert pure["specialized_derivatives"] == [0, 0, -46]
assert pure["bivariate_multiplicity_kappa"] == pure["specialized_multiplicity_k"] == 2

charged = check("charged_double_root", {
    3: (2, 0, ()), 7: (3, 0, ()), 23: (3, 0, (3,)),
    127: (7, 0, ()), 44449: (1, 2, (7, 127)),
    4089307: (2, 0, (23, 44449)),
}, 4089307)
assert charged["specialized_derivatives"] == [0, 0, -1070]
assert charged["jets_at_z_one"]["2"] == {"0": -10, "2": -21}
assert charged["bivariate_multiplicity_kappa"] == charged["specialized_multiplicity_k"] == 2

special = check("specialization_increases_multiplicity", {
    79: (4, 1, ()), 157: (1, 0, (79,)), 313: (1, 0, (157,)),
    2503: (3, 0, (313,)), 20023: (3, 0, (2503,)),
}, 20023)
assert special["jets_at_z_one"]["0"] == {"0": -5, "1": 1}
assert special["specialized_derivatives"][0:2] == [0, 36]
assert special["bivariate_multiplicity_kappa"] == 0
assert special["specialized_multiplicity_k"] == 1

three_free = check("three_free_double_root_with_core_excess_below_minus_one", {
    7: (3, 0, ()), 31: (5, 0, ()), 127: (7, 0, ()),
    223: (5, 0, (7,)), 7873: (1, 0, (31, 127)),
    14045431: (3, 0, (223, 7873)),
}, 14045431)
assert three_free["specialized_derivatives"] == [0, 0, -118]
assert three_free["bivariate_multiplicity_kappa"] == three_free["specialized_multiplicity_k"] == 2
assert three_free["epsilon_at_two"] == "9613488/14045431"
assert three_free["core_epsilon_at_two"] == "-18477374/14045431"
assert Fraction(three_free["core_epsilon_at_two"]) < -1
assert 3 not in three_free["labels"]

positive_log_second = check("unit_value_positive_second_log_derivative", {
    3: (2, 0, ()), 7: (3, 0, ()), 11: (2, 0, (3,)),
    1231: (4, 0, (7, 11)),
}, 1231)
assert positive_log_second["specialized_derivatives"] == [-1, -3, -18]
s, t, u = positive_log_second["specialized_derivatives"]
assert Fraction(u, s) - Fraction(t, s)**2 == 9

cases = [pure, charged, special, three_free, positive_log_second]
print(json.dumps({
    "status": "PASS",
    "scope": "FIVE_FIXED_GENUINE_LOCAL_TREES_NOT_COMPLETE_SOURCES_OR_H2_SOLUTIONS",
    "cases": cases,
    "distinct_primes_checked": len(set(p for case in cases for p in case["labels"])),
    "new_H2_witnesses": 0,
    "fresh_lean_runs": 0,
}, indent=2, sort_keys=True))
