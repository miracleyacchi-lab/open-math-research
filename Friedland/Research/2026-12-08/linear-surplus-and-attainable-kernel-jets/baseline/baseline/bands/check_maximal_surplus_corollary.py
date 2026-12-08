#!/usr/bin/env python3
"""Exact arithmetic controls after the new full-surplus sources were frozen."""

from fractions import Fraction
from pathlib import Path
import hashlib
import json

from check_deformation_tail import border_covered, cap, ceildiv, critical, profile


BASE = Path(__file__).resolve().parent
SOURCES = {
    "../geometry/FULL_GAMMA_STAR_CORE.md": "aaeea0cad1c4871ec6e02a237e071fd2f7d9b9036affba6f099c6036a4ede286",
    "../geometry/ONE_OVERFLOW_AND_LOWER_SURPLUSES.md": "89bcac76494fa6e19fc1d32a93c6c58ca35eee5f7447ea9a4ac000bba03b4ce6",
    "../root/OPENNESS_TRANSFER.md": "3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24",
    "UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md": "7c6a7d91231a9c634e399558c1f2f482e0359a0d3510ce9bbcdff34b8e204310",
}


def main():
    for name, sha in SOURCES.items():
        assert hashlib.sha256((BASE / name).read_bytes()).hexdigest() == sha, name
    large = [10001, 10003, 10005, 10007, 1000001, 1000003, 1000005,
             1000007, 1000000000001, 1000000000003, 1000000000005,
             1000000000007]
    dimensions = list(range(49, 2002, 2)) + large
    displayed = {49, 51, 53, 55, 65, 67, 69, 71, 99, 101, 103, 105,
                 1001, 10001, 10003, 10005, 10007, 1000001,
                 1000000000001}
    counts = {"dimensions": 0, "surplus_profiles": 0,
              "critical_carry_samples": 0, "border_samples": 0}
    geometry_inputs = {"maximal_star": 0, "one_overflow": 0,
                       "old_ordinary": 0}
    border_modes = {"direct_nu1": 0, "direct_nu3": 0,
                    "critical_width_one": 0}
    rows = []
    for a in dimensions:
        s, j = (a - 1) // 2, ((a - 1) // 2) % 4
        gmax = s - 1 + j
        g3 = cap(a, 3)
        gstar = g3 + 2
        assert gstar == (s - 1, s - 4, s - 3, s - 2)[j]
        assert gmax >= gstar > 0
        pmax = profile(a, 1, gmax)
        pstar = profile(a, 1, gstar)
        p3 = profile(a, 3, g3)
        mmax, mstar = pmax["m_start"], pstar["m_start"]
        assert mmax <= mstar
        assert mmax < a * a
        assert pmax["k"] <= s
        assert pmax["Z"] >= s * (2 * s - 1) * (s - 1)
        assert s * (2 * s - 1) * (s - 1) > (s + 2) * s * s
        assert pmax["Z"] > gmax * s * s
        c = a * (a - 2) ** 2
        tmax = Fraction(c, 2 * gmax) - Fraction(a - 2, 2)
        expansion = (
            a * a - Fraction(3 * a, 2) + 2 + Fraction(3, a - 3),
            a * a - Fraction(7 * a, 2) + 2 + Fraction(1, a - 1),
            a * a - Fraction(11 * a, 2) + 10 - Fraction(9, a + 1),
            a * a - Fraction(15 * a, 2) + 26 - Fraction(75, a + 3),
        )[j]
        assert tmax == expansion
        uniform_real = a * a + Fraction(9 * a, 2) + 52 + Fraction(441, a - 9)
        assert mstar < uniform_real < a * a + Fraction(9 * a, 2) + 64
        uniform_integer = ceildiv(2 * a * a + 9 * a + 128, 2)
        assert uniform_integer >= mstar

        # Exhaustively classify all surplus values for moderate dimensions;
        # the congruence proof is identical at arbitrary size.
        gammas = list(range(gmax, 0, -4)) if a <= 2001 else sorted(
            {gmax, gmax - 4, gmax - 8, gstar, (-a) % 4}, reverse=True)
        for gamma in gammas:
            if gamma <= 0:
                continue
            if gamma == gmax:
                which = "maximal_star"
            elif j == 3 and gamma == s - 2:
                which = "one_overflow"
            else:
                assert gamma <= s - 3
                which = "old_ordinary"
            geometry_inputs[which] += 1
            p = profile(a, 1, gamma)
            q0, k, z = p["q_start"], p["k"], p["Z"]
            samples = {q0, q0 + 1}
            if gamma > 4:
                e = 2 * a - 3
                qmax = (c - 1 - (gamma - 4) * e) // (4 * (gamma - 4))
                assert qmax >= q0
                samples.update({qmax, (q0 + qmax) // 2})
                _, next_gamma, _ = critical(a, s + 2 * (qmax + 1))
                assert 0 < next_gamma <= gamma - 4
            else:
                samples.update({q0 + 17, q0 + 10**12})
            for q in samples:
                m = s + 2 * q
                r, actual_gamma, sigma = critical(a, m)
                assert actual_gamma == gamma
                assert r == a * q + k
                assert sigma == gamma * q - z >= 0
                assert m >= mmax
                counts["critical_carry_samples"] += 1
            counts["surplus_profiles"] += 1

        targets = {mstar + d for d in range(10)}
        targets.update({max(mstar, p3["m_start"] + d) for d in (-2, -1, 0, 1, 2)})
        qmax = (c - 1 - (gstar - 4) * (2 * a - 3)) // (4 * (gstar - 4))
        endpoint = s + 2 * qmax
        targets.update({endpoint + d for d in range(4)})
        targets.update({mstar + 10**12, mstar + 10**12 + 1})
        for m in sorted(targets):
            mode = border_covered(a, m, gstar, g3, mstar)
            border_modes[mode] += 1
            counts["border_samples"] += 1
        if a in displayed:
            rows.append({"a": a, "j": j, "G_max": gmax,
                         "M_max_same_parity": mmax,
                         "same_parity": s % 2,
                         "G3": g3, "G_star": gstar,
                         "M_star_both_parities": mstar,
                         "simple_uniform_bound": uniform_integer})
        counts["dimensions"] += 1
    report = {
        "status": "PASS",
        "scope": "Exact arithmetic replay of the separately proved current-round detector corollary; no numerical geometry inference.",
        "frozen_source_sha256": SOURCES,
        "counts": counts, "geometry_input_classes": geometry_inputs,
        "border_modes": border_modes,
        "selected_thresholds": rows,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    dest = BASE / "MAXIMAL_SURPLUS_CHECKS.json"
    dest.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": "PASS", "counts": counts,
                      "geometry_input_classes": geometry_inputs,
                      "border_modes": border_modes,
                      "output": str(dest)}, indent=2))


if __name__ == "__main__":
    main()
