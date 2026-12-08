#!/usr/bin/env python3
"""Exact controls for the proved tail arithmetic, not a geometric rank proof."""

from fractions import Fraction
import json
import hashlib
from pathlib import Path
import random


def ceil_div(n, d):
    return -((-n) // d)


def critical(a, m):
    return ceil_div(a * m * m, a + 2 * m - 2)


def threshold(a, nu, g):
    h = (a + nu - 2) // 2
    k = (nu * a + g) // 4
    z = a * h * h - k * (a + 2 * h - 2)
    return h + 2 * ceil_div(z, g)


def main():
    rng = random.Random(20261208)
    dimensions = list(range(257, 4258, 2)) + [10001, 100001, 1000001]
    counts = {"dimensions": 0, "thresholds": 0, "critical_widths": 0,
              "cap_equalities": 0, "explicit_bounds": 0}
    rows = []
    for a in dimensions:
        counts["dimensions"] += 1
        s, h = (a - 1) // 2, (a + 1) // 2
        c = a * (a - 2) ** 2
        g1 = 4 * ((2 * a) // 5) - a
        k3 = (8 * a - 32) // 9
        g3 = 4 * k3 - 3 * a
        assert g3 > 0 and (g3 - a) % 4 == 0
        assert 9 * g3 <= 5 * a - 128 < 9 * (g3 + 4)
        assert 0 < k3 < a and k3 - 1 <= s * s
        if 9 * g3 == 5 * a - 128:
            counts["cap_equalities"] += 1
        m1, m3 = threshold(a, 1, g1), threshold(a, 3, g3)
        exact_bound = max(m1, m3)
        explicit = ceil_div(45 * a * a + 1271 * a + 49100, 50)
        assert exact_bound <= explicit
        counts["explicit_bounds"] += 1
        for nu, cap in [(1, g1), (3, g3)]:
            core = (a + nu - 2) // 2
            least = ((-nu * a) % 4) or 4
            levels = {least, cap}
            levels.update(least + 4 * rng.randrange((cap - least) // 4 + 1)
                          for _ in range(6))
            for g in sorted(levels):
                minimum = threshold(a, nu, g)
                theta = Fraction(c, 2 * g) - Fraction(a - 2, 2)
                assert minimum % 2 == core % 2
                assert minimum - 2 < theta <= minimum
                counts["thresholds"] += 1
                for m in [minimum - 2, minimum, minimum + 2,
                          minimum + 2 * a, minimum + 2 * rng.randrange(10**6)]:
                    q = (m - core) // 2
                    r = critical(a, m)
                    k = r - a * q
                    gamma = 4 * k - nu * a
                    den = a + 2 * m - 2
                    slack = r * den - a * m * m
                    z = a * core * core - k * (a + 2 * core - 2)
                    assert 0 <= slack < den
                    assert gamma * den == c + 4 * slack
                    assert q * gamma - z == slack
                    assert (gamma - 4) * den < c <= gamma * den
                    assert (gamma <= g) == (m >= minimum)
                    if m >= minimum:
                        assert gamma > 0 and q * gamma >= z
                    counts["critical_widths"] += 1
        # The parity-specific theorem is selected from the actual width,
        # never from the parity of the displayed common bound.
        for m in range(exact_bound, exact_bound + 20):
            nu, cap = (1, g1) if m % 2 == s % 2 else (3, g3)
            core = (a + nu - 2) // 2
            q = (m - core) // 2
            gamma = 4 * (critical(a, m) - a * q) - nu * a
            assert 0 < gamma <= cap
            counts["critical_widths"] += 1
        if a in [257, 259, 301, 501, 1001, 10001]:
            old_g3 = 4 * ((7 * (a - 1)) // 8) - 3 * a
            old_both = threshold(a, 1, old_g3 + 2)
            rows.append({"a": a, "nu1_cap": g1, "nu3_cap": g3,
                         "nu1_threshold": m1, "nu3_threshold": m3,
                         "both_parity_threshold": exact_bound,
                         "old_nu3_projection_cap_threshold": threshold(a, 3, old_g3),
                         "old_published_both_parity_threshold": old_both,
                         "retained_sufficient_threshold": min(old_both, exact_bound)})
    result = {"status": "PASS", "scope": "exact integer/rational arithmetic only",
              "counts": counts, "examples": rows,
              "tail_sha256": hashlib.sha256(Path(__file__).with_name(
                  "EXACT_BOTH_PARITY_TAIL.md").read_bytes()).hexdigest()}
    destination = Path(__file__).with_name("BOTH_PARITY_ARITHMETIC_CHECKS.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
