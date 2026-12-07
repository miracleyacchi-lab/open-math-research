"""Targeted integer controls for the all-h obstruction and conditional reductions.

The universal claims follow from the accompanying symbolic proofs.  This is not
an exhaustive scan, and it does not test or assert the missing head detectors.
"""

import json
from pathlib import Path


def ceildiv(n, d):
    assert d > 0
    return -((-n) // d)


def critical(a, m):
    D = a + 2 * m - 2
    r = ceildiv(a * m * m, D)
    gamma = 4 * r - 2 * a * m + a * (a - 2)
    sigma = r * D - a * m * m
    assert 0 <= sigma < D
    assert gamma * D - a * (a - 2) ** 2 == 4 * sigma
    assert gamma % 4 == (1 if m % 2 else 3)
    return r, gamma, sigma, D


def restricted_core(a, h, k, rho):
    p, b = a - rho, h - rho
    assert p > 0 and b > 0
    assert b == 1 or 2 * k >= p * b
    value = a * h * h - p * b * b
    value -= rho * min(k, b * b) + 2 * rho * min(k, p * b)
    unused = rho * rho * (a + 2 * b)
    assert value == unused + rho * max(0, b * b - k) + 2 * rho * max(0, p * b - k)
    return value


ODD_EPSILON = {1: 1, 3: -1, 5: -3, 7: 3}
EVEN_ETA = {1: -3, 3: 3, 5: 1, 7: -1}


def odd_endpoint(a):
    m = a * a
    r, gamma, sigma, D = critical(a, m)
    epsilon = ODD_EPSILON[a % 8]
    assert 2 * gamma == a + epsilon
    assert 8 * sigma == (2 * epsilon + 9) * a * a + (epsilon - 10) * a - 2 * epsilon
    minimum_gap = {
        1: (a + 1) * (11 * a + 13) // 8,
        3: (a - 1) * (7 * a - 5) // 8,
        5: (a - 3) * (a + 1) // 2,
        7: (a + 3) * (15 * a + 31) // 8,
    }[a % 8]
    controls = []
    for b in sorted({2, 4, 2 * ((a + 1) // 2), 2 * a}):
        h = gamma + b
        assert h < m and h % 2 == 1
        q = (m - h) // 2
        nu = 2 * h - a + 2
        k = r - a * q
        assert 4 * k == a * nu + gamma
        assert 8 * k == 4 * a * b + (2 * epsilon + 5) * a + epsilon
        Z = a * h * h - k * (a + 2 * h - 2)
        K = restricted_core(a, h, k, gamma)
        gap = K - gamma * q
        assert gap > 0 and gap >= minimum_gap
        assert K - Z - sigma == gap
        assert 2 * k >= (a - gamma) * b
        if b == 2:
            assert gap == minimum_gap
        controls.append({"b": b, "h": h, "nu": nu, "k": k,
                         "core_K": K, "core_defect": K - Z,
                         "final_conormal_lower_bound": gap})
    return {"a": a, "m": m, "gamma": gamma, "sigma": sigma,
            "D": D, "minimum_lower_bound": minimum_gap,
            "core_controls": controls}


def even_endpoint(a):
    m = a * a - 1
    r, gamma, sigma, D = critical(a, m)
    assert 2 * gamma == a + EVEN_ETA[a % 8]
    if a % 8 != 1:
        assert (2 * a + 5) * gamma + 1 > m
        return {"a": a, "m": m, "gamma": gamma,
                "unused_sector_width_obstruction": (2 * a + 5) * gamma + 1 - m}
    h, k = (a - 1) // 2, 3 * (a - 1) // 8
    assert h == gamma + 1
    q = (m - h) // 2
    assert r == a * q + k
    K = restricted_core(a, h, k, gamma)
    assert K == a * h * h - a - 2 * gamma * k
    assert K - gamma * q == gamma
    assert (2 * a + 13) * gamma + 3 > m
    assert (2 * a + 5) * (gamma + 4) + 1 > m
    rstar, gstar, sstar, Dstar = critical(a, m + 2)
    assert gstar == gamma and rstar == a * (q + 1) + k
    assert K == gamma * (q + 1)
    assert sstar == a * (k - 1)
    assert (2 * a + 13) * gamma + 3 > m + 2
    # Literal coordinate tangent support for the one-dimensional long core.
    if a <= 17:
        columns = {(i, 0, 0) for i in range(a)}
        columns |= {(ell, j, 0) for ell in range(k) for j in range(h)}
        columns |= {(ell, 0, j) for ell in range(k) for j in range(h)}
        assert len(columns) == a + 2 * gamma * k
        assert a * h * h - len(columns) == K
    return {"a": a, "m": m, "gamma": gamma, "h": h, "k": k,
            "core_K": K, "lower_bound_at_m": gamma,
            "sharp_boundary_m": m + 2, "boundary_q": q + 1,
            "boundary_slack": sstar, "boundary_denominator": Dstar,
            "detector_status": "NOT_ESTABLISHED"}


def smaller_reserve(a):
    assert a % 4 == 3
    m = a * a if a % 8 == 3 else a * a - 2
    r, gamma, sigma, D = critical(a, m)
    h, rho = (a - 1) // 2, (a - 3) // 2
    q = (m - h) // 2
    k = (a + gamma) // 4
    assert r == a * q + k
    assert gamma - rho == (1 if a % 8 == 3 else 3)
    assert k <= a - rho
    K = restricted_core(a, h, k, rho)
    assert K == rho * (a * (h + 1) - 2 * k)
    assert K == rho * q
    assert sigma == a * (k - 1) + (gamma - rho) * q
    return {"a": a, "m": m, "gamma": gamma, "rho": rho,
            "h": h, "k": k, "q": q, "core_K": K,
            "slack": sigma, "core_defect": a * (k - 1),
            "discarded_row_cost": (gamma - rho) * q,
            "detector_status": "NOT_ESTABLISHED"}


def main():
    selected = [7, 9, 11, 13, 15, 17, 19, 21, 31, 65, 101, 1001]
    data = {
        "status": "ALL_TARGETED_EXACT_CORE_CONTROLS_PASSED",
        "scope": "Symbolic proof controls; not an exhaustive scan or detector certificate",
        "odd_endpoints": [odd_endpoint(a) for a in selected],
        "even_endpoints": [even_endpoint(a) for a in selected],
        "smaller_reserve_reductions": [smaller_reserve(a) for a in selected if a % 4 == 3],
    }
    Path(__file__).with_name("CORE_OBSTRUCTION_CONTROLS.json").write_text(
        json.dumps(data, indent=2) + "\n")
    print(data["status"])
    print("endpoint first dimensions:", len(selected))
    print("all-h formula controls:", sum(len(x["core_controls"]) for x in data["odd_endpoints"]))
    print("conditional smaller-reserve targets:", len(data["smaller_reserve_reductions"]))
    print("No missing detector has been assumed or tested.")


if __name__ == "__main__":
    main()
