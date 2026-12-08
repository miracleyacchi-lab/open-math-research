#!/usr/bin/env python3
"""Exact arithmetic controls for the proved unrestricted-deformation tail.

No numerical rank test or geometric theorem is inferred from this script.
It checks the ceiling, residue, core-size, and inherited-border arithmetic.
"""

from fractions import Fraction
from pathlib import Path
import hashlib
import json


OUT = Path(__file__).with_name("DEFORMATION_TAIL_CHECKS.json")


def ceildiv(n, d):
    assert d > 0
    return -((-n) // d)


def critical(a, m):
    d = a + 2 * m - 2
    r = ceildiv(a * m * m, d)
    sigma = r * d - a * m * m
    gamma = 4 * r - 2 * a * m + a * (a - 2)
    assert 0 <= sigma < d
    assert gamma * d - a * (a - 2) ** 2 == 4 * sigma
    return r, gamma, sigma


def cap(a, nu):
    s = (a - 1) // 2
    upper = s - 3
    residue = (-a * nu) % 4
    return upper - (upper - residue) % 4


def profile(a, nu, gamma):
    s = (a - 1) // 2
    h = (a - 2 + nu) // 2
    assert (a * nu + gamma) % 4 == 0
    k = (a * nu + gamma) // 4
    z = a * h * h - k * (a + 2 * h - 2)
    e = 2 * a + nu - 4
    c = a * (a - 2) ** 2
    assert 4 * z == c - gamma * e
    assert 1 <= k < a
    assert k - 1 <= (h - 1) ** 2
    assert z > gamma * s * s
    q = ceildiv(z, gamma)
    m = h + 2 * q
    r, actual_gamma, sigma = critical(a, m)
    assert r == a * q + k
    assert actual_gamma == gamma
    assert sigma == gamma * q - z
    assert 0 <= sigma < gamma
    real_start = Fraction(c, 2 * gamma) - Fraction(a - 2, 2)
    assert real_start <= m < real_start + 2
    assert (m - h) % 2 == 0
    return {
        "a": a, "nu": nu, "h": h, "gamma": gamma, "k": k,
        "Z": z, "q_start": q, "m_start": m, "r_start": r,
        "sigma_start": sigma,
    }


def direct_covered(a, m, g1, g3):
    s = (a - 1) // 2
    _, gamma, _ = critical(a, m)
    return gamma <= (g1 if (m - s) % 2 == 0 else g3)


def border_covered(a, m, g1, g3, m1):
    s = (a - 1) // 2
    r, gamma, _ = critical(a, m)
    if (m - s) % 2 == 0:
        assert m >= m1
        assert gamma <= g1
        return "direct_nu1"
    if gamma <= g3:
        return "direct_nu3"
    previous = m - 1
    assert previous >= m1
    r0, g0, _ = critical(a, previous)
    assert g0 <= g1
    assert r - r0 == s + 1
    assert gamma == g0 + 2
    l = s + 1
    excess = 2 * r0 - (a - l) * (2 * previous - l + 1)
    assert excess > 0
    return "critical_width_one"


def main():
    counts = {"dimension_profiles": 0, "surplus_profiles": 0,
              "critical_carry_samples": 0, "direct_join_samples": 0,
              "border_samples": 0, "conditional_new_detector_profiles": 0}
    border_modes = {"direct_nu1": 0, "direct_nu3": 0,
                    "critical_width_one": 0}
    rows = []
    displayed = {13, 15, 17, 19, 21, 23, 49, 51, 53, 55, 65, 67,
                 69, 71, 99, 101, 103, 105, 1001, 10001, 1000001,
                 1000000000001, 1000000000003, 1000000000005,
                 1000000000007}
    dimensions = list(range(13, 1002, 2)) + sorted(displayed - set(range(13, 1002, 2)))
    for a in dimensions:
        assert a >= 13 and a % 2 == 1
        s = (a - 1) // 2
        j = s % 4
        g1, g3 = cap(a, 1), cap(a, 3)
        assert g1 == s - (5, 4, 3, 6)[j]
        assert g3 == s - (3, 6, 5, 4)[j]
        assert g1 > 0 and g3 > 0
        p1, p3 = profile(a, 1, g1), profile(a, 3, g3)
        m1, m3 = p1["m_start"], p3["m_start"]
        assert (m1 - m3) % 2 == 1
        direct_start = max(m1, m3) - 1
        border_start = m1 - 1 if j in (0, 3) else m1
        assert border_start <= direct_start
        if j in (0, 3):
            assert g3 == g1 + 2 and m3 < m1
        else:
            assert g3 == g1 - 2
        if a >= 17:
            bound = a * a + Fraction(17 * a, 2) + 123 + Fraction(1573, a - 13)
            assert direct_start < bound
            simpler = ceildiv(2 * a * a + 17 * a + 1034, 2)
            assert simpler >= direct_start
        for m in (direct_start, direct_start + 1, direct_start + 2,
                  direct_start + 10**6, direct_start + 10**6 + 1):
            assert direct_covered(a, m, g1, g3)
            counts["direct_join_samples"] += 1
        # Before the higher parity's first start, that parity is outside
        # the direct cap. This checks the exact join, not global failure.
        assert not direct_covered(a, direct_start - 1, g1, g3)

        targets = {border_start + d for d in range(8)}
        targets.update({max(border_start, m3 + d) for d in (-2, -1, 0, 1, 2)})
        targets.update({border_start + 10**6, border_start + 10**6 + 1})
        # Include the constant-G1 ceiling endpoint and the following carry.
        if g1 > 4:
            c = a * (a - 2) ** 2
            e = 2 * a - 3
            qmax = (c - 1 - (g1 - 4) * e) // (4 * (g1 - 4))
            endpoint = s + 2 * qmax
            targets.update({endpoint, endpoint + 1, endpoint + 2, endpoint + 3})
        for m in sorted(targets):
            if m >= border_start:
                mode = border_covered(a, m, g1, g3, m1)
                border_modes[mode] += 1
                counts["border_samples"] += 1

        for nu, maximum in ((1, g1), (3, g3)):
            # All surplus levels through a=1001; selected endpoint levels
            # in the much larger integer controls.
            gammas = list(range(maximum, 0, -4)) if a <= 1001 else sorted(
                {maximum, maximum - 4, maximum - 8, (-a * nu) % 4}, reverse=True)
            for gamma in gammas:
                if gamma <= 0:
                    continue
                p = profile(a, nu, gamma)
                q0, h, k, z = p["q_start"], p["h"], p["k"], p["Z"]
                samples = {q0, q0 + 1}
                if gamma > 4:
                    c = a * (a - 2) ** 2
                    e = 2 * a + nu - 4
                    qmax = (c - 1 - (gamma - 4) * e) // (4 * (gamma - 4))
                    assert qmax >= q0
                    samples.update({qmax, (q0 + qmax) // 2})
                    _, next_gamma, _ = critical(a, h + 2 * (qmax + 1))
                    assert 0 < next_gamma <= gamma - 4
                else:
                    samples.update({q0 + 17, q0 + 10**12})
                for q in samples:
                    m = h + 2 * q
                    r, actual_gamma, sigma = critical(a, m)
                    assert actual_gamma == gamma
                    assert r == a * q + k
                    assert sigma == gamma * q - z >= 0
                    counts["critical_carry_samples"] += 1
                counts["surplus_profiles"] += 1

        # Arithmetic only: geometry for the two extra caps is conditional.
        conditional = None
        if a >= 49:
            gstar = g3 + 2
            assert gstar == (s - 1, s - 4, s - 3, s - 2)[j]
            ps = profile(a, 1, gstar)
            ms = ps["m_start"]
            bound = a * a + Fraction(9 * a, 2) + 52 + Fraction(441, a - 9)
            assert ms < bound
            assert ceildiv(2 * a * a + 9 * a + 128, 2) >= ms
            for m in range(ms, ms + 8):
                border_covered(a, m, gstar, g3, ms)
            conditional = {"G_star": gstar, "M_star": ms}
            counts["conditional_new_detector_profiles"] += 1
        if a in displayed:
            rows.append({"a": a, "j": j, "G1": g1, "G3": g3,
                         "M1": m1, "M3": m3,
                         "M_direct": direct_start,
                         "M_border": border_start,
                         "conditional_new_detector": conditional})
        counts["dimension_profiles"] += 1

    report = {
        "status": "PASS",
        "scope": "Exact arithmetic controls; universal geometry is proved in the accompanying note, not inferred from these checks.",
        "source_commit": "042f31c8f89d9b3c4906a3b42063079875451b36",
        "counts": counts,
        "border_modes": border_modes,
        "selected_thresholds": rows,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": report["status"], "counts": counts,
                      "border_modes": border_modes, "output": str(OUT)}, indent=2))


if __name__ == "__main__":
    main()
