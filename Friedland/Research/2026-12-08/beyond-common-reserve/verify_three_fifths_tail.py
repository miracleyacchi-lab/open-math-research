#!/usr/bin/env python3
"""Arithmetic controls for the proved full three-fifths and sharper tails."""

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import random

from verify_sharp_tail import ceil_div, critical, poly_add, poly_mul, threshold


def main():
    # Multiply the rational division identity by 6(a-6).
    lhs = poly_add(poly_mul([0, 5], poly_mul([-2, 1], [-2, 1])),
                   [-3 * x for x in poly_mul([-2, 1], [-6, 1])])
    rhs = poly_add(poly_mul([-36, 6],
                           [Fraction(43, 3), Fraction(7, 6), Fraction(5, 6)]),
                   [480])
    assert lhs == rhs
    allowance = Fraction(43, 3) + Fraction(80, 251) + 2
    assert allowance == Fraction(12539, 753)
    assert 17 - allowance == Fraction(262, 753) > 0
    rng = random.Random(2026120835)
    dimensions = list(range(257, 4258, 2)) + [10001, 100001, 1000001]
    counts = {"dimensions": 0, "cap_equalities": 0,
              "thresholds": 0, "critical_widths": 0,
              "small_axis_endpoint_cases": 0,
              "large_axis_exact_dominance_cases": 0}
    examples = []
    small_axes = []
    for a in dimensions:
        counts["dimensions"] += 1
        c = a * (a - 2) ** 2
        g1 = 4 * ((2 * a) // 5) - a
        k3 = (9 * a) // 10
        g3 = 4 * k3 - 3 * a
        g20 = 4 * ((8 * a - 5) // 9) - 3 * a
        k_plus = min((41 * a - 116) // 45, (10 * a) // 11)
        g_plus = 4 * k_plus - 3 * a
        epsilon_plus = 4 * (k_plus % 2)
        assert 0 < g3 < a and (g3 - a) % 4 == 0
        assert 5 * g3 <= 3 * a < 5 * (g3 + 4)
        assert g3 >= Fraction(3 * a - 18, 5)
        assert g1 >= Fraction(3 * a - 16, 5)
        assert g3 >= g20 and k3 < a
        assert g_plus >= g3 and 0 < k_plus < a
        assert 45 * g_plus <= 29 * a - 464
        assert 11 * g_plus <= 7 * a - epsilon_plus
        next_gamma = g_plus + 4
        next_epsilon = 4 * ((k_plus + 1) % 2)
        assert not (45 * next_gamma <= 29 * a - 464
                    and 11 * next_gamma <= 7 * a - next_epsilon)
        if 5 * g3 == 3 * a:
            counts["cap_equalities"] += 1
        m1, m3 = threshold(a, 1, g1), threshold(a, 3, g3)
        result = max(m1, m3)
        m3_plus = threshold(a, 3, g_plus)
        result_plus = max(m1, m3_plus)
        established = max(m1, threshold(a, 3, g20))
        explicit = ceil_div(5 * a * a + 7 * a + 102, 6)
        sharp_explicit = ceil_div(15 * a * a + 11 * a + 234, 18)
        assert result <= established and result <= explicit
        assert result_plus <= result and result_plus <= sharp_explicit
        if a >= 277:
            g_witness = g1 + 2
            k_witness = (3 * a + g_witness) // 4
            epsilon_witness = 4 * (k_witness % 2)
            assert 45 * g_witness <= 29 * a - 464
            assert 11 * g_witness <= 7 * a - epsilon_witness
            assert g_witness <= g_plus
            assert Fraction(c, g1 * (g1 + 2)) > 2
            assert m3_plus < m1 and result_plus == m1
        else:
            counts["small_axis_endpoint_cases"] += 1
            small_axes.append({"a": a, "intersection_cap": g_plus,
                               "nu1_threshold": m1,
                               "intersection_nu3_threshold": m3_plus,
                               "intersection_both_parity_threshold": result_plus,
                               "both_parity_nu1_explicit_bound": sharp_explicit})
        for nu, cap in sorted({(1, g1), (3, g3), (3, g_plus)}):
            h = (a + nu - 2) // 2
            least = (-nu * a) % 4 or 4
            levels = {least, cap}
            levels.update(least + 4 * rng.randrange((cap - least) // 4 + 1)
                          for _ in range(6))
            for g in levels:
                minimum = threshold(a, nu, g)
                theta = Fraction(c, 2 * g) - Fraction(a - 2, 2)
                assert minimum % 2 == h % 2
                assert minimum - 2 < theta <= minimum
                counts["thresholds"] += 1
                for m in [minimum - 2, minimum, minimum + 2,
                          minimum + 2 * a, minimum + 2 * rng.randrange(10**6)]:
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
                    assert (gamma <= g) == (m >= minimum)
                    if m >= minimum:
                        assert gamma > 0 and q > 0 and q * gamma >= z
                        if nu == 3:
                            assert k <= k_plus < a and z > gamma
                    counts["critical_widths"] += 1
        for m in range(result_plus, result_plus + 20):
            nu, cap = (1, g1) if m % 2 == ((a - 1) // 2) % 2 else (3, g_plus)
            h = (a + nu - 2) // 2
            gamma = 4 * (critical(a, m) - a * ((m - h) // 2)) - nu * a
            assert 0 < gamma <= cap
            counts["critical_widths"] += 1
        if a in [257, 259, 301, 501, 1001, 10001]:
            examples.append({"a": a, "nu1_cap": g1, "nu3_three_fifths_cap": g3,
                             "nu1_threshold": m1, "nu3_threshold": m3,
                             "three_fifths_both_parity_threshold": result,
                             "intersection_cap": g_plus,
                             "intersection_nu3_threshold": m3_plus,
                             "intersection_both_parity_threshold": result_plus,
                             "established_cap20_threshold": established,
                             "three_fifths_explicit_bound": explicit,
                             "both_parity_nu1_explicit_bound": sharp_explicit})
    # Independently stress the exact larger-axis dominance, with no sampling
    # of residues and without relying on the floating asymptotic coefficient.
    for a in range(277, 100002, 2):
        g1 = 4 * ((2 * a) // 5) - a
        g_witness = g1 + 2
        k_witness = (3 * a + g_witness) // 4
        epsilon_witness = 4 * (k_witness % 2)
        k_plus = min((41 * a - 116) // 45, (10 * a) // 11)
        g_plus = 4 * k_plus - 3 * a
        assert 45 * g_witness <= 29 * a - 464
        assert 11 * g_witness <= 7 * a - epsilon_witness
        assert g_witness <= g_plus
        assert Fraction(a * (a - 2) ** 2, g1 * (g1 + 2)) > 2
        assert threshold(a, 3, g_plus) < threshold(a, 1, g1)
        counts["large_axis_exact_dominance_cases"] += 1
    here = Path(__file__).resolve().parent
    artifact = here / "FULL_THREE_FIFTHS_TAIL.md"
    report = {"status": "PASS", "scope": "exact arithmetic only; full geometric input separately paper-audited",
              "symbolic_division_identity": "PASS",
              "constant_and_rounding_at_a257": str(allowance),
              "strict_margin_below_17": str(17 - allowance),
              "counts": counts, "examples": examples,
              "small_axis_exact_table": small_axes,
              "tail_sha256": hashlib.sha256(artifact.read_bytes()).hexdigest(),
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "arithmetic_helper_sha256": hashlib.sha256((here / "verify_sharp_tail.py").read_bytes()).hexdigest(),
              "geometric_source_sha256": hashlib.sha256((here / "FULL_UNIVERSAL_DETECTOR.md").read_bytes()).hexdigest(),
              "geometric_review_sha256": hashlib.sha256((here / "FULL_UNIVERSAL_INDEPENDENT_AUDIT.md").read_bytes()).hexdigest()}
    (here / "THREE_FIFTHS_ARITHMETIC_CHECKS.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
