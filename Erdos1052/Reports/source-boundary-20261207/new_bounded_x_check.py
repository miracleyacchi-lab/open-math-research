#!/usr/bin/env python3
"""Exact auxiliary checks for new_bounded_x_attempt.md.

The three exact E fixtures are outside H2 (e < 41). The power-gcd box
contains arithmetic identities only, not alleged ordinary-admissible sources.
No finite search is used to prove a uniform finiteness statement.
"""
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
import json


def factor(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def valuation(n, p):
    assert n > 0
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def abundance(labels):
    ans = Fraction(1)
    for p in labels:
        ans *= Fraction(p + 1, p)
    return ans


def exact_fixture(a, e):
    suppliers = {}
    colour = {}
    roots = {2: set(), 5: set()}
    forests = {2: set(), 5: set()}
    queue = []

    def supply(n, source_colour, supplier):
        for q, exponent in factor(n).items():
            if q in (2, 5):
                continue
            assert exponent == 1, (a, e, n, q, exponent)
            assert q not in suppliers, (a, e, q, suppliers.get(q), supplier)
            suppliers[q] = supplier
            colour[q] = source_colour
            forests[source_colour].add(q)
            queue.append(q)
            if supplier[0] == "source":
                roots[source_colour].add(q)

    supply(2**a + 1, 2, ("source", 2))
    supply(5**e + 1, 5, ("source", 5))
    rows = {}
    cursor = 0
    while cursor < len(queue):
        p = queue[cursor]
        cursor += 1
        fs = factor(p + 1)
        children = set(fs) - {2, 5}
        rows[p] = {
            "h": fs.get(2, 0), "w": fs.get(5, 0),
            "children": children,
        }
        supply(p + 1, colour[p], ("row", p))

    labels = forests[2] | forests[5]
    lhs = (2**a + 1) * (5**e + 1) * prod(p + 1 for p in labels)
    rhs = 2**(a + 1) * 5**e * prod(labels)
    assert lhs == rhs
    c = valuation(2**a + 1, 5)
    X = c + sum(rows[p]["w"] for p in forests[2])
    Y = sum(rows[p]["h"] for p in forests[5])
    assert sum(rows[p]["h"] for p in labels) == a
    assert c + sum(rows[p]["w"] for p in labels) == e
    assert Fraction(2**a + 1, 2**a) * abundance(forests[2]) == Fraction(5**X, 2**Y)
    assert Fraction(5**e + 1, 5**e) * abundance(forests[5]) == Fraction(2**(Y + 1), 5**X)
    return {"a": a, "e": e, "D": forests, "roots": roots,
            "rows": rows, "c": c, "X": X, "Y": Y}


fixtures = [exact_fixture(2, 1), exact_fixture(6, 1), exact_fixture(18, 4)]
pair_results = []
for old in fixtures:
    for new in fixtures:
        if old["e"] != new["e"] or old["a"] >= new["a"]:
            continue
        if not old["D"][2] <= new["D"][2]:
            continue
        assert old["D"][5] == new["D"][5]
        assert (old["X"], old["Y"]) == (new["X"], new["Y"])
        assert old["c"] == new["c"]
        a, ap, c = old["a"], new["a"], old["c"]
        stay = old["roots"][2] & new["roots"][2]
        expected_stay = gcd(2**a + 1, 2**ap + 1) // 5**c
        assert prod(stay) == expected_stay
        current = set(old["D"][2])
        current_roots = set(old["roots"][2])
        M = 5**c * prod(current_roots)
        assert M == 2**a + 1
        steps = []
        for p in sorted(new["D"][2] - current):
            row = new["rows"][p]
            h, w, children = row["h"], row["w"], row["children"]
            assert h >= 1 and w == 0
            assert children <= current_roots
            J = prod(children)
            K = 5**c * prod(current_roots - children)
            next_M = 2**h * M - K
            current_roots.difference_update(children)
            current_roots.add(p)
            current.add(p)
            assert next_M == 5**c * prod(current_roots)
            steps.append({"p": p, "h": h, "J": J, "K": K,
                          "M_before": M, "M_after": next_M})
            M = next_M
        delta = sum(s["h"] for s in steps)
        assert delta == ap - a
        assert M == 2**ap + 1
        weighted_sum = 0
        suffix_h = 0
        for step in reversed(steps):
            weighted_sum += step["K"] * 2**suffix_h
            suffix_h += step["h"]
        assert weighted_sum == 2**delta - 1
        pair_results.append({
            "old": [a, old["e"]], "new": [ap, new["e"]],
            "X": old["X"], "Y": old["Y"], "c": c,
            "ordinary_old_roots": sorted(old["roots"][2]),
            "ordinary_roots_retained_as_roots": sorted(stay),
            "delta": delta, "steps": steps,
            "weighted_sum": weighted_sum,
        })

assert len(pair_results) == 1
assert pair_results[0]["steps"] == [
    {"p": 7, "h": 3, "J": 1, "K": 5, "M_before": 5, "M_after": 35},
    {"p": 13, "h": 1, "J": 7, "K": 5, "M_before": 35, "M_after": 65},
]

# General integer identities, with no primality/closure claim on these sources.
gcd_checks = 0
equal_c_pairs = 0
nondivisibility_turnover_checks = 0
different_dyadic_checks = 0
for a in range(1, 65):
    for ap in range(1, 65):
        common = gcd(2**a + 1, 2**ap + 1)
        same_dyadic = valuation(a, 2) == valuation(ap, 2)
        expected = 2**gcd(a, ap) + 1 if same_dyadic else 1
        assert common == expected
        gcd_checks += 1
        if ap <= a:
            continue
        c = valuation(2**a + 1, 5)
        cp = valuation(2**ap + 1, 5)
        if c != cp or c > 1:
            continue
        equal_c_pairs += 1
        old_ordinary = (2**a + 1) // 5**c
        new_ordinary = (2**ap + 1) // 5**c
        stay_product = gcd(old_ordinary, new_ordinary)
        consumed_product = old_ordinary // stay_product
        assert (consumed_product == 1) == (ap % a == 0 and (ap // a) % 2 == 1)
        if same_dyadic:
            g = gcd(a, ap)
            assert stay_product == (2**g + 1) // 5**c
            assert consumed_product == (2**a + 1) // (2**g + 1)
            if ap % a != 0:
                assert a >= 3 and a >= 3 * g
                assert consumed_product > 2**(a - g - 1)
                assert consumed_product**3 > 2**(2*a - 3)
                nondivisibility_turnover_checks += 1
        else:
            assert c == 0 and stay_product == 1
            assert consumed_product == 2**a + 1
            different_dyadic_checks += 1

output = {
    "status": "PASS",
    "scope": "Exact arithmetic regressions only; no H2 finiteness assertion.",
    "exact_E_controls": [[x["a"], x["e"]] for x in fixtures],
    "all_controls_outside_H2": True,
    "genuine_fixed_e_nested_pairs": pair_results,
    "genuine_nondivisible_exponent_fixed_e_pairs": 0,
    "arithmetic_gcd_box": {"a_min": 1, "a_max": 64,
                           "a_prime_min": 1, "a_prime_max": 64,
                           "cases": gcd_checks},
    "equal_c_increasing_arithmetic_pairs": equal_c_pairs,
    "nondivisibility_mass_bound_arithmetic_checks": nondivisibility_turnover_checks,
    "different_dyadic_arithmetic_checks": different_dyadic_checks,
    "arithmetic_box_claimed_to_be_E_or_admissible_sources": False,
    "full_forest_theorem_formally_verified": False,
    "lean_run": False,
}
destination = Path(__file__).with_suffix(".json")
destination.write_text(json.dumps(output, indent=2) + "\n")
print(json.dumps(output, indent=2))
