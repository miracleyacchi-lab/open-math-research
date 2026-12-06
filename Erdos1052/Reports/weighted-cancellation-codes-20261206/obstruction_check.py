#!/usr/bin/env python3
"""Independent exact arithmetic checks for HISTORY_AND_OBSTRUCTIONS.md.

Standard library only. This does not import the main weighted-code verifier.
The fixed leaf families are relaxed targets, not genuine source solutions.
"""

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm, prod
import json
from pathlib import Path


def prime_by_trial_division(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def smooth_row(p, beta, gamma):
    q = p + 1
    b = c = 0
    while q % beta == 0:
        b += 1
        q //= beta
    while q % gamma == 0:
        c += 1
        q //= gamma
    assert q == 1
    return b, c


def leaf_cube(ps, beta, gamma, d, k):
    charges = [smooth_row(p, beta, gamma) for p in ps]
    H = sum(b for b, c in charges)
    W = sum(c for b, c in charges)
    assert k >= W
    t = gamma**k - beta**d
    assert t > 0 and gcd(t, 10) == 1
    cuts = []
    for mask in range(1 << len(ps)):
        remain = [i for i in range(len(ps)) if not ((mask >> i) & 1)]
        h = sum(charges[i][0] for i in remain)
        w = sum(charges[i][1] for i in remain)
        R = prod(ps[i] for i in remain)
        V = beta**h * gamma**w
        delta = V - R
        u = gamma ** (k - w) * R - beta ** (d + h)
        g = gcd(u, delta)
        assert u > 0 and delta >= 0 and g >= 1 and t % g == 0
        assert u + gamma ** (k - w) * delta == beta**h * t
        assert gcd(g, R) == 1
        x, y = delta // g, u // g
        q = t // g
        assert q * beta**h == y + gamma ** (k - w) * x
        assert q * R == gamma**w * y + beta**d * x
        cuts.append({"mask": mask, "delta": delta, "u": u, "g": g,
                     "L": max(x, y), "h": h, "w": w})
    pairs = 0
    for i, a in enumerate(cuts):
        for b in cuts[:i]:
            sym = a["mask"] ^ b["mask"]
            D = prod(ps[j] for j in range(len(ps)) if (sym >> j) & 1)
            assert a["g"] * b["g"] < t * D
            pairs += 1
    initial_M = gamma ** (k - W) * prod(ps)
    assert initial_M // prod(ps) == gamma ** (k - W)
    assert prod(ps) // prod(ps) == 1  # full-frontier reverse modulus
    return t, cuts, pairs, H, W


def main():
    S2, S5 = [3, 7, 31], [19, 79, 199]
    assert all(prime_by_trial_division(p) for p in S2 + S5)
    assert len(set(S2 + S5)) == 6
    F2 = prod(Fraction(p + 1, p) for p in S2)
    F5 = prod(Fraction(p + 1, p) for p in S5)
    assert F2 == Fraction(1024, 651)
    assert F5 == Fraction(320000, 298699)
    assert F2 * F5 < 2
    assert F2 < Fraction(5, 3) < Fraction(7, 4) < 2 / F5

    models = []
    pair_checks = low_level_checks = dual_checks = 0
    for X in [18, 21, 49, 164]:
        B = 5**X
        Y = B.bit_length() - 1
        A = 2**Y
        assert 5 * A <= 3 * B and 4 * B <= 7 * A and Y >= 9
        t2, c2, pairs, H2, W2 = leaf_cube(S2, 2, 5, Y, X)
        pair_checks += pairs
        t5, c5, pairs, H5, W5 = leaf_cube(S5, 5, 2, X, Y + 1)
        pair_checks += pairs
        dual_checks += len(c2) + len(c5)
        assert t2 + t5 == A and gcd(t2, t5) == 1
        assert t2 * t5 >= A - 1
        assert max(c["delta"] for c in c2) == 373
        assert max(c["delta"] for c in c5) == 21301
        assert c2[0]["u"] != 1 and c5[0]["u"] != 1
        for c in c2[:-1]:
            assert c["g"] <= 373
            assert 217 * c["u"] >= 61 * A
        for c in c5[:-1]:
            assert c["g"] <= 21301
            assert 160000 * c["u"] >= 93495 * A
        assert c2[-1]["L"] == c5[-1]["L"] == 1
        assert c2[-1]["g"] == t2 and c5[-1]["g"] == t5
        LK = 1
        for K in range(2, 51):
            LK = lcm(LK, K)
            s2, s5 = gcd(t2, LK), gcd(t5, LK)
            assert s2 * s5 == gcd(t2 * t5, LK)
            lowprod = prod(gcd(c["g"], LK) for c in c2 + c5)
            cap = gcd(t2 * t5, LK) ** 4  # both cubes have N=8
            assert cap % lowprod == 0
            low_level_checks += 1
        models.append({
            "X": X, "Y": Y,
            "transfer_ratio": str(Fraction(B, A)),
            "t2": str(t2), "t5": str(t5),
            "binary": {
                "min_nonempty_height": str(min(c["L"] for c in c2[:-1])),
                "max_nonempty_cancellation": max(c["g"] for c in c2[:-1]),
                "initial_residual": str(c2[0]["u"]),
                "initial_residual_equals_one": False,
                "terminal_height": 1,
            },
            "five": {
                "min_nonempty_height": str(min(c["L"] for c in c5[:-1])),
                "max_nonempty_cancellation": max(c["g"] for c in c5[:-1]),
                "initial_residual": str(c5[0]["u"]),
                "initial_residual_equals_one": False,
                "terminal_height": 1,
            },
            "is_actual_E_or_H2": False,
        })

    P = [3, 7, 11, 13, 19, 37, 79, 109, 157, 313]
    assert all(prime_by_trial_division(p) for p in P)
    n = 2**18 * 5**4 * prod(P)
    assert (2**18 + 1) * (5**4 + 1) * prod(p + 1 for p in P) == 2 * n
    R, V = 7 * 37, 2**6 * 5
    delta, u = V - R, 5**2 * R - 2**12
    assert delta == 61 and u == 2379 and gcd(delta, u) == 61
    assert gcd(61, n) == 1

    # Optional elementary corollary: simultaneous quadratic and linear factors
    # are bounded by the product of the selected distinct ordinary labels.
    leaf_pool = [3, 7, 19, 31, 79, 127, 199, 499, 1999]
    composite_gcd_checks = 0
    for r in range(3, 7):
        for ps in combinations(leaf_pool, r):
            RR = prod(ps)
            E0 = 0
            for i, p in enumerate(ps):
                for q in ps[:i]:
                    E0 = gcd(E0, lcm(p - q, p + q + 1))
            for t in [1, 3, 7, 9, 21, 61, 127, 8191]:
                cq = gcd(t, E0)
                cl = gcd(t, gcd(*(2 * p + 1 for p in ps)))
                assert 9 * cq ** (r - 1) < RR**2
                assert cl**r < RR
                composite_gcd_checks += 1

    output = {
        "status": "PASS",
        "scope": "Exact finite checks for obstructions; not a proof of H2 or an independent replay of the main weighted-code theorem.",
        "implementation": "Python standard library only; imports no main/previous audit code.",
        "counts_overlap": True,
        "counts": {
            "relaxed_two_source_families": len(models),
            "dual_cut_checks": dual_checks,
            "weighted_pair_checks": pair_checks,
            "joint_low_prime_power_checks": low_level_checks,
            "mixed_modulus_root_product_checks": composite_gcd_checks,
            "genuine_E_control": 1,
        },
        "leaf_sets": {"binary": S2, "five": S5},
        "leaf_abundances": {"binary": str(F2), "five": str(F5)},
        "known_E_control": {"a": 18, "e": 4, "n": str(n),
                            "delta": 61, "u": 2379, "g": 61,
                            "cancellation_prime_divides_n": False,
                            "is_H2": False},
        "relaxed_models": models,
    }
    target = Path(__file__).with_suffix(".json")
    target.write_text(json.dumps(output, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({"status": output["status"], "output": str(target),
                      "counts": output["counts"]}, ensure_ascii=False))


if __name__ == "__main__":
    main()
