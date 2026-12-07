"""Exact integer endpoints for the coefficient-one two-parity tail.

Square-root ceilings are evaluated with integer arithmetic.  The infinite
claims are proved in COEFFICIENT_ONE_TAIL.md; this is a targeted replay of the
root gates, strict switches, and reported thresholds, not a dimension scan.
"""

import json
from math import isqrt
from pathlib import Path


def cd(n, d):
    assert d > 0
    return -((-n) // d)


def ceil_surd(c, n, d):
    """The exact ceiling of (c+sqrt(n))/d."""
    b = cd(c + isqrt(n), d)
    if d * b < c or (d * b - c) ** 2 < n:
        b += 1
    assert d * b >= c and (d * b - c) ** 2 >= n
    assert d * (b - 1) < c or (d * (b - 1) - c) ** 2 < n
    return b


def critical(a, m):
    D = a + 2 * m - 2
    r = cd(a * m * m, D)
    g = 4 * r - 2 * a * m + a * (a - 2)
    sigma = r * D - a * m * m
    assert 0 <= sigma < D
    assert g * D - a * (a - 2) ** 2 == 4 * sigma
    return r, g, sigma


def params(a, nu, g):
    s = (a - 1) // 2
    h = s + (nu == 3)
    assert (a * nu + g) % 4 == 0
    k = (a * nu + g) // 4
    E = a + 2 * h - 2
    Z = a * h * h - k * E
    assert 4 * Z == a * (a - 2) ** 2 - g * E
    return h, k, E, Z


def check_gates(a, nu, g):
    s = (a - 1) // 2
    h, k, E, Z = params(a, nu, g)
    assert 0 < g <= s - 3
    p, b = a - g, h - g
    T = max(2, cd(2 * k, p))
    assert T <= b and b * b - k >= T * (b - 1)
    assert k <= b * b and k <= p * b
    if nu == 1:
        assert 5 * g <= 3 * a and T == 2
    else:
        assert 5 * (g - 1) <= 3 * (a - 5)
        assert g - 1 <= (a - 5) // 2 - 2
        assert T <= 4
    return {"surplus": g, "h": h, "k": k, "p": p, "b": b,
            "T": T, "pair_core_margin": b * b - k - T * (b - 1),
            "E": E, "Z": Z}


def old_tail(a):
    repairs = {15: (3, 3, 612), 17: (3, 5, 975), 21: (1, 7, 1841),
               23: (3, 7, 2513), 29: (3, 9, 5181)}
    if a in repairs:
        nu, g, bound = repairs[a]
    else:
        g = 2 * ((a - 3) // 6) + 1
        nu = 1 if (a + g) % 4 == 0 else 3
        _, _, _, bound = params(a, nu, g)
    h, _, _, _ = params(a, nu, g)
    return h + 2 * cd(bound, g)


def parity_tail(a, nu):
    s = (a - 1) // 2
    h = s + (nu == 3)
    B = max(3, ceil_surd(7, 24 * a - 87, 8)) if nu == 1 else max(4, ceil_surd(15, 56 * a - 23, 8))
    residue = (-a * nu) % 4
    cap = h - B
    G = cap - (cap - residue) % 4
    assert G > 0
    gates = check_gates(a, nu, G)
    h, k, E, Z = params(a, nu, G)
    q = cd(Z, G)
    M = h + 2 * q
    assert q > s * s
    assert critical(a, M)[0:2] == (a * q + k, G)
    endpoint = None
    if G > 4:
        next_gates = check_gates(a, nu, G - 4)
        endpoint = cd(next_gates["Z"], G - 4) - 1
        assert critical(a, h + 2 * endpoint)[0] == a * endpoint + k
        assert critical(a, h + 2 * (endpoint + 1))[0] == a * (endpoint + 1) + k - 1
    check_gates(a, nu, residue)
    return {"nu": nu, "B": B, "Gamma": G, "q": q, "M": M,
            "gates": gates, "first_level_last_q": endpoint}


def bridge(a, one, three):
    lower = min(one["Gamma"], three["Gamma"])
    delta = lower + 2
    nu = 1 if one["Gamma"] > three["Gamma"] else 3
    other = 4 - nu
    check_gates(a, nu, delta)
    check_gates(a, other, lower)
    h, k, E, Z = params(a, nu, delta)
    oh, ok, oE, oZ = params(a, other, lower)
    q0, oq = cd(Z, delta), cd(oZ, lower)
    last = oq - (1 if nu == 1 else 2)
    assert q0 <= last
    s = (a - 1) // 2
    checks = []
    for q in sorted({q0, last, last + 1}):
        m, r = h + 2 * q, a * q + k
        assert critical(a, m)[0] == r
        assert r - s * (m - s // 2) > 0
        overcount = r + s + 1 - critical(a, m + 1)[0]
        assert overcount == (q == last + 1)
        checks.append({"q": q, "width_one_overcount": overcount})
    assert h + 2 * (last + 1) + 1 == oh + 2 * oq
    assert critical(a, oh + 2 * oq)[0] == a * oq + ok
    return {"leading_nu": nu, "delta": delta, "companion_surplus": lower,
            "L": h + 2 * q0, "q0": q0, "last_bridge_q": last,
            "direct_companion_q": oq, "checks": checks}


def clean_bound(a):
    u = isqrt(a)
    if u * u < a:
        u += 1
    M0 = a * a + 4 * a * u + 4 * a
    C, D0 = a * (a - 2) ** 2, 2 * M0 + a - 2
    exact = (a - 2 * u - 13) * D0 - 2 * C
    assert exact == a * (4 * a * u - 9 * a - 16 * u * u - 122 * u - 127) + 4 * u + 26
    lower = a * (19 * a - 1789) + 4 * u + 26
    assert exact >= lower > 0
    s = (a - 1) // 2
    for m in [M0, M0 + 1]:
        r, g, sigma = critical(a, m)
        nu = 1 if m % 2 == s % 2 else 3
        assert g <= s - u - 3
        check_gates(a, nu, g)
        h, k, _, Z = params(a, nu, g)
        q = (m - h) // 2
        assert r == a * q + k and g * q >= Z
    return {"ceil_sqrt_a": u, "M0": M0, "polynomial_margin": exact}


def record(a):
    one, three = parity_tail(a, 1), parity_tail(a, 3)
    return {"a": a, "nu1": one, "nu3": three,
            "M": max(one["M"], three["M"]), "previous_L": old_tail(a),
            "optional_bridge": bridge(a, one, three),
            "clean_bound": clean_bound(a) if a >= 101 else None}


def main():
    primary = [101, 151, 201, 501, 1001, 10001]
    controls = [13, 17, 19, 23, 25, 29, 31, 41, 51, 59, 61]
    records = [record(a) for a in controls + primary]
    data = {"status": "ALL_EXACT_COEFFICIENT_ONE_CONTROLS_PASSED",
            "scope": "Integer endpoint and gate controls; no numerical rank extrapolation",
            "primary_table_first_dimensions": primary, "records": records}
    directory = Path(__file__).parent
    (directory / "COEFFICIENT_ONE_CONTROLS.json").write_text(json.dumps(data, indent=2) + "\n")
    rows = [r for r in records if r["a"] in primary]
    lines = ["| a | Gamma1 | Gamma3 | M1 | M3 | M=max(M1,M3) | Previous L |",
             "|---:|---:|---:|---:|---:|---:|---:|"]
    lines += [f"|{r['a']}|{r['nu1']['Gamma']}|{r['nu3']['Gamma']}|{r['nu1']['M']}|{r['nu3']['M']}|{r['M']}|{r['previous_L']}|" for r in rows]
    (directory / "DIRECT_THRESHOLD_TABLE.md").write_text("\n".join(lines) + "\n")
    optional = ["| a | Optional bridge L | Direct M |", "|---:|---:|---:|"]
    optional += [f"|{r['a']}|{r['optional_bridge']['L']}|{r['M']}|" for r in rows]
    (directory / "OPTIONAL_BRIDGE_TABLE.md").write_text("\n".join(optional) + "\n")
    print(data["status"])
    print("first dimensions:", len(records))
    print("direct parity caps:", 2 * len(records))
    print("strict bridge endpoint controls:", sum(len(r["optional_bridge"]["checks"]) for r in records))
    print("\n".join(lines))


if __name__ == "__main__":
    main()
