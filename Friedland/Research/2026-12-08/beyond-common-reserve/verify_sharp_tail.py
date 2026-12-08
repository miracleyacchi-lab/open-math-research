#!/usr/bin/env python3
"""Exact cap-20 tail arithmetic controls; this is not a geometric rank proof."""

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import random


def ceil_div(n, d):
    assert d > 0
    return -((-n) // d)


def critical(a, m):
    return ceil_div(a * m * m, a + 2 * m - 2)


def threshold(a, nu, g):
    assert nu in (1, 3) and g > 0 and (nu * a + g) % 4 == 0
    h = (a + nu - 2) // 2
    k = (nu * a + g) // 4
    z = a * h * h - k * (a + 2 * h - 2)
    return h + 2 * ceil_div(z, g)


def poly_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0)
            + (q[i] if i < len(q) else 0) for i in range(n)]


def poly_mul(p, q):
    result = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            result[i + j] += x * y
    return result


def symbolic_checks():
    # Multiply the exact rational division by 2(5a-56).
    lhs = poly_add(poly_mul([0, 9], poly_mul([-2, 1], [-2, 1])),
                   [-x for x in poly_mul([-2, 1], [-56, 5])])
    rhs = poly_add(poly_mul([-112, 10],
                           [Fraction(9647, 125), Fraction(299, 50),
                            Fraction(9, 10)]),
                   [Fraction(2 * 533232, 125)])
    assert lhs == rhs
    constant_at_257 = (Fraction(9647, 125)
                       + Fraction(533232, 125 * (5 * 257 - 56)) + 2)
    assert constant_at_257 == Fraction(2539329, 30725)
    assert 83 - constant_at_257 == Fraction(10846, 30725) > 0
    assert Fraction(9, 10) - Fraction(5, 6) == Fraction(1, 15)
    assert Fraction(299, 50) - Fraction(11, 18) == Fraction(1208, 225)
    return {"division_identity": "PASS",
            "constant_and_rounding_at_a257": str(constant_at_257),
            "strict_margin_below_83": str(83 - constant_at_257),
            "nu1_bound_difference_coefficients": ["70", "1208/225", "1/15"]}


def main():
    rng = random.Random(2026120820)
    dimensions = list(range(257, 4258, 2)) + [10001, 100001, 1000001]
    counts = {"dimensions": 0, "thresholds": 0, "critical_widths": 0,
              "cap_equalities": 0, "explicit_bounds": 0,
              "padding_endpoints": 0, "historical_cap_comparisons": 0}
    examples = []
    symbolic = symbolic_checks()
    for a in dimensions:
        counts["dimensions"] += 1
        s = (a - 1) // 2
        c = a * (a - 2) ** 2
        g1 = 4 * ((2 * a) // 5) - a
        k3 = (8 * a - 5) // 9
        g3 = 4 * k3 - 3 * a
        g128 = 4 * ((8 * a - 32) // 9) - 3 * a
        old_g3 = 4 * ((7 * (a - 1)) // 8) - 3 * a
        assert 0 < g3 < a and (g3 - a) % 4 == 0
        assert 9 * g3 <= 5 * a - 20 < 9 * (g3 + 4)
        assert Fraction(5 * a - 56, 9) < g3
        assert g3 == g128 + 12
        assert 0 < k3 < a and k3 - 1 < a <= s * s
        if 9 * g3 == 5 * a - 20:
            counts["cap_equalities"] += 1

        m1, m3 = threshold(a, 1, g1), threshold(a, 3, g3)
        current = max(m1, m3)
        frozen = max(m1, threshold(a, 3, g128))
        older = threshold(a, 1, old_g3 + 2)
        explicit = ceil_div(45 * a * a + 299 * a + 4150, 50)
        nu1_explicit = ceil_div(15 * a * a + 11 * a + 234, 18)
        assert m1 <= nu1_explicit <= explicit
        assert current <= explicit and current <= frozen
        assert min(older, current) <= min(older, frozen)
        counts["explicit_bounds"] += 1
        counts["historical_cap_comparisons"] += 1

        # Exact same-tuple perfect-padding endpoint for the full cap-20 proof.
        epsilon = 0 if (3 * a + g3) % 8 == 0 else 4
        n = a - epsilon
        u = (3 * n + g3) // 8
        delta = a - u - epsilon // 2
        assert (3 * n + g3) % 8 == 0
        assert 2 * u + 3 * epsilon // 4 == k3
        assert n - u >= g3 and delta - g3 >= 2
        if g3 >= (a - 5) // 2:
            blocks = (n - g3) // 4
            assert (n - g3) % 4 == 0
            assert blocks <= g3 <= 5 * blocks
            assert (g3 - blocks) % 2 == 0
        counts["padding_endpoints"] += 1

        for nu, cap in ((1, g1), (3, g3)):
            h = (a + nu - 2) // 2
            least = ((-nu * a) % 4) or 4
            levels = {least, cap}
            levels.update(least + 4 * rng.randrange((cap - least) // 4 + 1)
                          for _ in range(6))
            for g in sorted(levels):
                minimum = threshold(a, nu, g)
                theta = Fraction(c, 2 * g) - Fraction(a - 2, 2)
                assert minimum % 2 == h % 2
                assert minimum - 2 < theta <= minimum
                assert minimum > a and minimum - 2 > h
                k_cap = (nu * a + g) // 4
                z_cap = a * h * h - k_cap * (a + 2 * h - 2)
                assert 4 * z_cap == c - g * (a + 2 * h - 2)
                counts["thresholds"] += 1
                widths = [minimum - 2, minimum, minimum + 2,
                          minimum + 2 * a, minimum + 2 * rng.randrange(10**6)]
                for m in widths:
                    q = (m - h) // 2
                    r = critical(a, m)
                    k = r - a * q
                    gamma = 4 * k - nu * a
                    den = a + 2 * m - 2
                    slack = r * den - a * m * m
                    z = a * h * h - k * (a + 2 * h - 2)
                    assert 0 <= slack < den
                    assert gamma * den == c + 4 * slack
                    assert q * gamma - z == slack
                    assert (gamma - 4) * den < c <= gamma * den
                    assert gamma > 0 and (gamma + nu * a) % 4 == 0
                    assert (gamma <= g) == (m >= minimum)
                    if m >= minimum:
                        assert q > 0 and q * gamma >= z
                        if nu == 3:
                            assert k <= k3 < a and z > gamma
                    counts["critical_widths"] += 1

        for m in range(current, current + 20):
            nu, cap = (1, g1) if m % 2 == s % 2 else (3, g3)
            h = (a + nu - 2) // 2
            q = (m - h) // 2
            gamma = 4 * (critical(a, m) - a * q) - nu * a
            assert 0 < gamma <= cap
            counts["critical_widths"] += 1

        if a in [257, 259, 301, 501, 1001, 10001]:
            examples.append({"a": a, "nu1_cap": g1, "nu3_cap20": g3,
                             "nu1_threshold": m1, "nu3_threshold": m3,
                             "both_parity_threshold": current,
                             "frozen_cap128_threshold": frozen,
                             "older_published_both_parity_threshold": older,
                             "retained_union_threshold": min(older, current),
                             "explicit_bound": explicit})

    here = Path(__file__).resolve().parent
    report = {"status": "PASS", "scope": "exact integer/rational arithmetic only",
              "symbolic": symbolic, "counts": counts, "examples": examples,
              "tail_sha256": hashlib.sha256((here / "EXACT_SHARP_TAIL.md").read_bytes()).hexdigest(),
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (here / "SHARP_TAIL_ARITHMETIC_CHECKS.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
