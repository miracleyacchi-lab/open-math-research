"""Targeted exact ceiling checks for QUADRATIC_BOTH_PARITY_TAIL.md.

Only integer arithmetic is used. No tensor matrices or rank claims are tested.
The arbitrary-parameter theorem is the proof in the accompanying manuscript.
"""

import json
from pathlib import Path


def ceildiv(n, d):
    assert d > 0
    return -((-n) // d)


def rank_count(a, m):
    return ceildiv(a * m * m, 2 * m + a - 2)


def parameters(a, nu, surplus):
    s = (a - 1) // 2
    h = s if nu == 1 else s + 1
    assert (nu * a + surplus) % 4 == 0
    k = (nu * a + surplus) // 4
    E = a + 2 * h - 2
    Z = a * h * h - k * E
    C = a * (a - 2) ** 2
    assert 4 * Z == C - surplus * E
    return h, k, E, Z


def geometric_gates(a, nu, surplus):
    s = (a - 1) // 2
    h, k, _, _ = parameters(a, nu, surplus)
    base = 3 if nu == 1 else 5
    return (a >= base * surplus and s >= surplus + 3
            and k <= a - surplus
            and k - 1 <= (h - surplus - 1) ** 2)


def check_plateau(a, nu, d):
    h, k, E, Z = parameters(a, nu, d)
    lo = ceildiv(Z, d)
    assert lo >= 1
    for q in [lo, lo + 1]:
        m = h + 2 * q
        r = a * q + k
        assert r * (2 * m + a - 2) - a * m * m == d * q - Z
        assert r == rank_count(a, m)
    assert a * (lo - 1) + k < rank_count(a, h + 2 * (lo - 1))
    endpoint = None
    if d > 4:
        h0, k0, _, Z0 = parameters(a, nu, d - 4)
        assert h0 == h and k0 == k - 1 and Z0 == Z + E
        endpoint = ceildiv(Z0, d - 4) - 1
        assert endpoint >= lo
        assert a * endpoint + k == rank_count(a, h + 2 * endpoint)
        assert a * (endpoint + 1) + k == rank_count(a, h + 2 * (endpoint + 1)) + 1
    return {"surplus": d, "first_q": lo, "last_q": endpoint}


def check_dimension(a):
    assert a >= 13 and a % 2
    s = (a - 1) // 2
    C = a * (a - 2) ** 2
    G = a - 4 * ceildiv(a, 5)
    t = G + 2
    assert G > 0 and G % 4 == a % 4
    assert 5 * G <= a < 5 * (G + 4)
    assert geometric_gates(a, 3, G)
    if a == 15:
        assert not geometric_gates(a, 1, t)
        assert geometric_gates(a, 1, 1)
        h3, k3, E3, Z3 = parameters(a, 3, 3)
        h1, k1, E1, Z1 = parameters(a, 1, 1)
        assert (h3, k3, Z3) == (8, 12, 612)
        assert (h1, k1, Z1) == (7, 4, 627)
        for q in [204, 205, 624, 625, 626]:
            m, r = h3 + 2 * q, a * q + k3
            assert r == rank_count(a, m)
            assert r - s * (m - s // 2) == q - 23 > 0
            candidate = r + s + 1
            assert candidate * (2 * (m + 1) + a - 2) - a * (m + 1) ** 2 == 5 * q - 595
            assert candidate == rank_count(a, m + 1) + (q >= 626)
        assert h1 + 2 * Z1 == 1261
        assert a * Z1 + k1 == rank_count(a, 1261)
        return {"a": a, "L": 416, "exception": True,
                "even_start_q": 204, "last_bridge_q": 625,
                "odd_direct_q": 627, "odd_direct_width": 1261}

    assert geometric_gates(a, 1, t)
    # The inequalities are monotone; check the ends and the adjacent end level.
    endpoint_checks = {}
    for nu, top in [(1, t), (3, G)]:
        low = (-nu * a) % 4
        levels = sorted({low, top, max(low, top - 4), min(top, low + 4)})
        assert low in [1, 3]
        for d in levels:
            assert geometric_gates(a, nu, d)
        endpoint_checks[str(nu)] = [check_plateau(a, nu, d) for d in levels]

    h1, k, E1, Z1 = parameters(a, 1, t)
    h3, k3, E3, Z3 = parameters(a, 3, G)
    q1, q3 = ceildiv(Z1, t), ceildiv(Z3, G)
    assert Z3 == Z1 + 3 * s + 1 - 2 * k
    assert k3 == k + s and h1 == s and h3 == s + 1
    assert a >= 3 * t
    assert Z1 > t * s * s
    assert q1 >= s * s and q1 < q3
    L = s + 2 * q1
    p = s % 2
    assert L == 2 * ceildiv(C - t * (a - 2 + 2 * p), 4 * t) + p
    assert t * (2 * L + a - 2) >= C
    assert t * (2 * (L - 2) + a - 2) < C
    assert L >= a and L < 3 * a * a

    bridge_checks = []
    for q in sorted({q1, q1 + 1, q3 - 2, q3 - 1, q3}):
        if q < q1:
            continue
        m, r = s + 2 * q, a * q + k
        assert r == rank_count(a, m)
        budget = r - s * (m - s // 2)
        assert budget == q + k - s * s + s * (s // 2) > 0
        candidate = r + s + 1
        target = rank_count(a, m + 1)
        slack = candidate * (2 * (m + 1) + a - 2) - a * (m + 1) ** 2
        assert slack == (t + 2) * q - Z1 + 2 * k + s
        assert (candidate == target) == (G * q < Z3)
        assert candidate == target + (q == q3)
        bridge_checks.append({"q": q, "candidate_minus_critical": candidate - target})

    # Boundary obstruction for these family and forward-transfer rules.
    qprev = q1 - 1
    target_m = s + 1 + 2 * qprev
    assert target_m == L - 1
    target_k = rank_count(a, target_m) - a * qprev
    assert 4 * target_k - 3 * a == G + 4
    old_count = rank_count(a, L - 2)
    assert old_count + s + 1 > rank_count(a, L - 1)

    if a >= 17:
        numerator = a ** 3 - 15 * a * a - 32 * a + 36
        assert numerator == (a - 17) * (a * a + 2 * a + 2) + 70 > 0
        assert 5 * t >= a - 6

    return {"a": a, "G": G, "t": t, "k": k, "Z1": Z1,
            "q1": q1, "L": L, "q3": q3,
            "nu1_already_in_old_multitriple": 5 * t <= a - 2,
            "bridge_checks": bridge_checks, "plateau_checks": endpoint_checks}


def main():
    # Congruence/boundary cases plus a few large exact examples; no width scan.
    dimensions = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35,
                  37, 41, 43, 47, 51, 55, 63, 79, 101, 1001, 100001]
    results = [check_dimension(a) for a in dimensions]
    expected = {13: 258, 15: 416, 17: 630, 19: 541, 23: 1005, 25: 934,
                31: 2593, 41: 4436, 51: 6779, 101: 26002}
    for row in results:
        if row["a"] in expected:
            assert row["L"] == expected[row["a"]]
    output = {"status": "ALL_TARGETED_CEILING_AND_GATE_CHECKS_PASSED",
              "dimensions_checked": dimensions,
              "scope": "Exact arithmetic only; no rank tests or full width scans.",
              "results": results}
    path = Path(__file__).with_name("quadratic_arithmetic_checks.json")
    path.write_text(json.dumps(output, indent=2) + "\n")
    print(output["status"])
    print("dimensions:", len(dimensions))
    print("table:", json.dumps({a: expected[a] for a in expected}, sort_keys=True))


if __name__ == "__main__":
    main()
