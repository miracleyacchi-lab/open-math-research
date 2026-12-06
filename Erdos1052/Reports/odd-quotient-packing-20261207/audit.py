#!/usr/bin/env python3
"""Exact finite regressions for the quotient packing proof; not an H2 proof.

Primary implementation. Uses SymPy factorint/isprime below 2**64; no other
audit module or independent checker's fixtures are imported.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, prod, isqrt
import json
import platform
import sympy


@lru_cache(None)
def factor(n):
    assert 1 <= n < 2**64
    d = {int(p): int(e) for p, e in sympy.factorint(n).items()}
    assert prod(p**e for p, e in d.items()) == n
    assert all(sympy.isprime(p) for p in d)
    return d


@lru_cache(None)
def forest(T):
    todo = [p for p in factor(T) if p not in (2, 5)]
    vertices = set()
    while todo:
        p = todo.pop()
        if p in vertices:
            continue
        vertices.add(p)
        todo.extend(q for q in factor(p + 1) if q not in (2, 5))
    supply = Counter({p: e for p, e in factor(T).items() if p not in (2, 5)})
    children = {}
    for p in vertices:
        d = factor(p + 1)
        children[p] = frozenset(q for q in d if q not in (2, 5))
        assert all(q < p for q in children[p])
        supply.update({q: e for q, e in d.items() if q not in (2, 5)})
    return {
        "T": T, "vertices": frozenset(vertices), "children": children,
        "legal": all(supply[p] == 1 for p in vertices),
        "supply": supply,
        "H": sum(factor(p + 1).get(2, 0) for p in vertices),
        "W": factor(T).get(5, 0) + sum(factor(p + 1).get(5, 0) for p in vertices),
        "F": prod((F(p + 1, p) for p in vertices), start=F(1)),
        "leaves": frozenset(p for p in vertices if not children[p]),
    }


def gap(a0, B):
    Q0 = 2**a0 + 1
    rows = []
    for w in range(B + 1):
        numerator = Q0 * 5**w
        v = numerator.bit_length() - 1
        delta = F(numerator, 2**v) - 1
        assert 0 < delta < 1
        rows.append((delta, w, v))
    return min(rows)


def least_power_multiple(x, target):
    k = 0
    while 2**k * x < target:
        k += 1
    return k


def thresholds(a0, B):
    delta, w, v = gap(a0, B)
    A = least_power_multiple(delta, 4)
    m = least_power_multiple(delta, 8 * (B + 2))
    assert m >= 2
    return delta, A, m, w, v


def leaf_palette(m, B):
    assert m <= 60
    M = 2**m
    pairs = []
    for w in range(B + 1):
        for h in range(1, m + 1):
            p = 2**h * 5**w - 1
            if p <= M and p not in (2, 5) and sympy.isprime(p):
                pairs.append((p, h, w))
    assert len({p for p, _, _ in pairs}) == len(pairs)
    pi = sum(bool(sympy.isprime(h)) for h in range(2, m + 1))
    assert len(pairs) <= pi + (m - 2)**2 // 4 <= m*m // 4
    return pairs


def pair_oversupply(A, B):
    supply = Counter()
    for T in (A["T"], B["T"]):
        supply.update({p: e for p, e in factor(T).items() if p not in (2, 5)})
    for p in A["vertices"] | B["vertices"]:
        supply.update({q: e for q, e in factor(p + 1).items() if q not in (2, 5)})
    return sorted(p for p, e in supply.items() if e > 1)


counts = Counter()
quotients = []
for a0 in range(1, 13):
    Q0 = 2**a0 + 1
    for t in range(3, 60 // a0 + 1, 2):
        a = a0 * t
        assert (2**a + 1) % Q0 == 0
        Q = (2**a + 1) // Q0
        S = forest(Q)
        counts["quotients_fully_factored"] += 1
        if not S["legal"]:
            continue
        counts["ordinary_admissible_quotients"] += 1
        counts["legal_quotient_but_illegal_full_source"] += not forest(2**a + 1)["legal"]
        assert Q * S["F"] == 2**S["H"] * 5**S["W"]
        U = F(5**S["W"] * Q0) / F(2)**(a - S["H"])
        assert U == S["F"] * (1 + F(1, 2**a)) > 1
        for B in (S["W"], S["W"] + 1, S["W"] + 3):
            delta, A, m, _, _ = thresholds(a0, B)
            assert U >= 1 + delta
            G = a0 + 3*B + 1
            assert delta >= F(1, 2**G)
            m0 = G + (B + 2).bit_length() + 3
            assert 2**(G + 2) * delta >= 4
            assert 2**m0 * delta >= 8*(B + 2)
            counts["exact_gap_and_threshold_checks"] += 1
            if a >= A:
                low = S["leaves"] & {p for p, _, _ in leaf_palette(m, B)}
                assert low
                counts["nonempty_quotient_leaf_hits"] += 1
        quotients.append((a0, t, S))

collision_examples = []
for (a0, t, A), (b0, u, B) in combinations(quotients, 2):
    if a0 != b0 or gcd(t, u) != 1:
        continue
    assert gcd(A["T"], B["T"]) == 1
    joint_exponent = a0*t*u
    assert (pow(2, joint_exponent, A["T"]*B["T"]) + 1) % (A["T"]*B["T"]) == 0
    counts["coprime_quotient_pairs"] += 1
    overlap = A["vertices"] & B["vertices"]
    over = pair_oversupply(A, B)
    assert bool(overlap) == bool(over)
    if overlap:
        assert max(overlap) in over
        leaves = A["leaves"] & B["leaves"]
        assert leaves
        counts["certified_joint_source_collisions"] += 1
        collision_examples.append({"a0": a0, "t": t, "u": u,
                                   "common_leaf": min(leaves),
                                   "oversupply": over, "joint_exponent": joint_exponent})

# The small shared label need not itself be oversupplied.
A, B = forest(11), forest(43)
assert A["legal"] and B["legal"]
assert A["leaves"] & B["leaves"] == {3}
assert pair_oversupply(A, B) == [11]
counts["shared_leaf_not_collision_vertex_control"] += 1

# Normalization includes negative a-H; these are arithmetic controls, not sources.
for a0, B in product(range(1, 13), range(0, 9)):
    delta, _, _ = gap(a0, B)
    for w in range(B + 1):
        N = (2**a0 + 1) * 5**w
        for v in range(-8, N.bit_length()):
            U = F(N) / F(2)**v
            if U > 1:
                assert U >= 1 + delta
                counts["signed_dyadic_normalizations"] += 1

# Rational separation used in the proof; no floating logarithms.
for den in range(2, 101):
    for num in range(1, den):
        d = F(num, den)
        assert (1+d)/(1+d/4) > 1/(1-d/4)
        counts["rational_separation_controls"] += 1

# Distinct smooth leaves and arbitrary pure/mixed forest path bounds.
for m in range(2, 41):
    for B in (0, 1, 3, 8):
        leaf_palette(m, B)
        counts["leaf_palette_count_checks"] += 1

relaxed = forest(43*103*37*31)
assert relaxed["legal"] and relaxed["F"] > 2
counts["ordinary_forest_with_abundance_above_two"] += 1
all_forests = [S for _, _, S in quotients] + [relaxed]
for S in all_forests:
    for m in range(1, 16):
        if S["leaves"] and min(S["leaves"]) > 2**m:
            reciprocal = sum((F(1, p) for p in S["vertices"]), start=F(0))
            assert reciprocal <= F(2*S["W"] + 4, 2**m)
            counts["all_leaves_high_reciprocal_bounds"] += 1

# Finite graph consequence. These incidence families are combinatorial controls,
# not claims that every family is realizable by quotient prime forests.
for h in range(1, 5):
    labels = range(h)
    for n in range(1, 8):
        for colors in product(labels, repeat=n):
            if h**n > 5000 and tuple(colors) != tuple(i % h for i in range(n)):
                continue
            histogram = Counter(colors)
            edges = sum(c*(c-1)//2 for c in histogram.values())
            assert 2*h*edges >= n*(n-h)
            counts["colored_clique_density_controls"] += 1

# Known exact E controls (all outside the archived H2).
known_E = [(2, 1), (6, 1), (18, 4)]
controls = []
for a, e in known_E:
    D2, D5 = forest(2**a+1), forest(5**e+1)
    assert D2["legal"] and D5["legal"]
    assert not (D2["vertices"] & D5["vertices"])
    P = D2["vertices"] | D5["vertices"]
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P) == 2**(a+1)*5**e*prod(P)
    roots = {p for p in factor(2**a+1) if p not in (2, 5)}
    rootH = sum(factor(p+1).get(2, 0) for p in roots)
    rootW = sum(factor(p+1).get(5, 0) for p in roots)
    J = prod(q for p in roots for q in D2["children"][p])
    FR = prod((F(p+1, p) for p in roots), start=F(1))
    assert F(J) == (2**a+1)*FR / (2**rootH * 5**(factor(2**a+1).get(5, 0)+rootW))
    assert rootH == len(roots)  # even a in these three controls
    X = D2["W"]
    Y = (5**X).bit_length()-1
    assert D2["H"] == a-Y
    assert D2["H"]-rootH == a-Y-len(roots)
    counts["known_exact_E_controls"] += 1
    counts["exact_root_layer_balances"] += 1
    controls.append({"a": a, "e": e, "X": X, "N": str(2**a*5**e*prod(P)), "J": J})

# Integer-only domination of the three-log constant. Matveev is cited,
# not reproved or certified by this finite numerical comparison.
assert 14 * 30**6 * 3**5 * 2 < 10 * 10**12
counts["matveev_constant_integer_domination"] += 1

tables = []
for a0, B in product((1, 2, 6, 10, 18), (0, 1, 3, 10, 20, 40)):
    d, A, m, w, v = thresholds(a0, B)
    palette = leaf_palette(m, B)
    G = 10**12*(a0+2)*((a0+3*B+1).bit_length()+2)
    mm = G + (B+2).bit_length()+3
    tables.append({"a0": a0, "relative_budget_B": B, "delta": str(d),
                   "attaining_w": w, "normalizing_v": v, "a_threshold_A": A,
                   "leaf_height_m": m, "leaf_cutoff_M": str(2**m),
                   "exact_palette_count": len(palette), "coarse_packing_bound": m*m//4,
                   "matveev_G": G, "matveev_height_m": mm,
                   "matveev_coarse_packing_bound": mm*mm//4})

output = {"status": "PASS", "python": platform.python_version(), "sympy": sympy.__version__,
          "counts": dict(sorted(counts.items())), "tables": tables,
          "collision_examples": collision_examples, "known_E_controls": controls,
          "scope": {"quotient_exponent_test_limit": 60,
                    "new_H2_solutions": 0, "new_Lean_execution": False,
                    "finite_tests_prove_general_theorem": False,
                    "Matveev_dependency": "external cited theorem; integer constant only checked",
                    "F_above_two_fixture": "relaxed complete prime forest, not a quotient witness",
                    "root_mass_asymptotic_controls_a_ge_64": 0,
                    "counts_may_overlap": True}}
print(json.dumps(output, indent=2, ensure_ascii=False, sort_keys=True))
