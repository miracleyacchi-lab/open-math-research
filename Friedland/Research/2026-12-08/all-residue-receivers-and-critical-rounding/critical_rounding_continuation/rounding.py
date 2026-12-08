"""Closed critical pair/triple rounding and mixed dimension-budget gates.

All arithmetic is integral.  The mixed test checks only the necessary
dimension budget, not actual independence of shared long arms.
"""
from math import gcd


def ceil_div(numerator, denominator):
    return -((-numerator) // denominator)


def critical(a, m):
    if a < 9 or a % 2 != 1 or m < a:
        raise ValueError("Require odd a>=9 and m>=a.")
    h, L = m - 1, 2 * (m - 1)
    r = ceil_div(a * m * m, a + L)
    H = m * m - r
    sigma = r * (a + L) - a * m * m
    assert L * r == a * H + sigma
    assert 0 <= sigma < a + L < 2 * L
    d0 = (-a) % 3
    return {"a": a, "m": m, "h": h, "L": L, "r": r,
            "H": H, "sigma": sigma, "p": (a - 3) // 2,
            "d0": d0, "g0": (a - 2 * d0) // 3,
            "M": ceil_div(a, 3)}


def independent_profile(a, m):
    data = critical(a, m)
    H, L, r, sigma = (data[x] for x in ("H", "L", "r", "sigma"))
    p, d0, g0, M = (data[x] for x in ("p", "d0", "g0", "M"))
    n, b = divmod(H, L)
    if b == 0:
        F, phase, D, G = 0, "theta=0", p, 1
    elif 3 * b <= L:
        F, phase, D, G = M, "0<theta<=1/3", d0, g0
    elif 2 * b <= L:
        F, phase, D, G = (a + 1) // 2, "1/3<theta<=1/2", p, 1
    elif 3 * b <= 2 * L:
        F, phase, D, G = 2 * M, "1/2<theta<=2/3", d0, g0
    else:
        F, phase, D, G = a, "2/3<theta<1", p, 1
    t2, t3 = ceil_div(2 * H, L), ceil_div(3 * H, L)
    cost = a * n + F
    assert cost == D * t2 + G * t3
    waste = L * cost - a * H
    assert waste - sigma == L * (cost - r)
    rho = r % a
    residues = {d: (d * rho) % a for d in (2, 3)}
    threshold_counts = {d: d * (r // a) + (d * rho) // a
                        + int(L * residues[d] > d * sigma) for d in (2, 3)}
    assert threshold_counts == {2: t2, 3: t3}
    rigidity_denominator = 2 if a % 3 == 0 else 3
    small_slack = rigidity_denominator * sigma < L
    if small_slack:
        assert (cost <= r) == ((3 * r) % a == 0)
    if sigma == 0:
        assert gcd(a, r) == a // gcd(a, m - 1)
        assert (cost <= r) == (gcd(a, m - 1) in (1, 3))
    return dict(data, t2=t2, t3=t3, phase=phase,
                theta_numerator=b, theta_denominator=L,
                optimal_D=D, optimal_G=G, minimum_pure_cost=cost,
                signed_cost_deficit=cost - r,
                positive_cost_deficit=max(0, cost - r),
                uniform_deficit_bound=max(0, M - 1 - sigma // L),
                minimum_ceiling_waste=waste, pure_budget_feasible=cost <= r,
                critical_residue=rho, small_slack_rigidity_applies=small_slack)


def local_range(a, m):
    data = critical(a, m)
    t3 = ceil_div(3 * data["H"], data["L"])
    n, s = divmod(t3, 3)
    t3_floor = (3 * data["H"]) // data["L"]
    n_floor, s_floor = divmod(t3_floor, 3)
    t2_floor = (2 * data["H"]) // data["L"]
    t2_ceiling = ceil_div(2 * data["H"], data["L"])
    bound = 3 * (m // 2) - (3 if m % 2 == 0 else 2)
    return {"a": a, "m": m, "r": data["r"], "t3": t3,
            "n": n, "s": s, "parity_upper_bound": bound,
            "lower_r_bound": ceil_div(10 * m - 1, 3),
            "r_lower_bound_holds": data["r"] >= ceil_div(10 * m - 1, 3),
            "r_upper_bound_holds": 3 * data["r"] < m * m + 2 * m,
            "t3_above_width": t3 > m, "n_at_least_three": n >= 3,
            "parity_upper_bound_holds": t3 <= bound,
            "required_local_width": 2 * n + s + 2 if s else 2 * n,
            "local_width_holds": m >= (2 * n + s + 2 if s else 2 * n),
            "external_count_nonnegative": data["r"] >= t3,
            "t2_floor": t2_floor, "t2_ceiling": t2_ceiling,
            "pair_floor_and_ceiling_range_holds": 2 <= t2_floor <= t2_ceiling <= m,
            "t3_floor": t3_floor, "n_floor": n_floor, "s_floor": s_floor,
            "floor_n_at_least_three": n_floor >= 3,
            "floor_required_local_width": 2 * n_floor + s_floor + 2 if s_floor else 2 * n_floor,
            "floor_local_width_holds": m >= (2 * n_floor + s_floor + 2 if s_floor else 2 * n_floor)}


def mixed_cost(a, m, G, k):
    """Exact minimum oversaturation among pure counts for one D,G split."""
    data = critical(a, m)
    if G < 1 or G % 2 != 1 or 3 * G > a or not 0 <= k <= data["r"]:
        raise ValueError("Invalid split or mixed-label count.")
    D = (a - 3 * G) // 2
    L, H, r, sigma = (data[x] for x in ("L", "H", "r", "sigma"))
    f2, z2 = divmod(2 * H, L)
    f3, z3 = divmod(3 * H, L)
    F = D * f2 + G * f3
    q = r - k - F
    types = sorted([(L - z2 if z2 else L, D if z2 else 0, 2),
                    (L - z3 if z3 else L, G if z3 else 0, 3)])
    left, cost = max(0, q), 0
    purchases = []
    for price, count, dimension in types:
        take = min(left, count)
        cost += take * price
        left -= take
        purchases.append({"block_dimension": dimension, "discount_price": price,
                          "discount_count": count, "purchased": take})
    cost += L * left
    lower_corank = L * k - sigma + cost
    assert lower_corank >= 0
    return {"D": D, "G": G, "mixed_labels": k, "floor_total": F,
            "extra_pure_points_after_floors": q,
            "minimum_oversaturation": cost, "critical_slack": sigma,
            "minimum_dimension_lower_bound": lower_corank,
            "maximum_available_mixed_long_arm_dimension": L * k,
            "dimension_budget_feasible": cost <= sigma,
            "discount_purchases": purchases,
            "scope": "Dimension-budget feasibility only; no shared-map independence asserted."}


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(multiplier, x):
    return multiplier * x[0], multiplier * x[1]


def sub(x, y):
    return add(x, scale(-1, y))


def integer_interval(inequalities, maximum):
    """Intersect 0<=j<=maximum with A+B*j>=0; no enumeration."""
    lo, hi = 0, maximum
    for A, B in inequalities:
        if B > 0:
            lo = max(lo, ceil_div(-A, B))
        elif B < 0:
            hi = min(hi, A // (-B))
        elif A < 0:
            return None
    return [lo, hi] if lo <= hi else None


def mixed_intervals(a, m, k):
    """Eliminate all D,G choices for the numerical k-mixed-label gate."""
    data = critical(a, m)
    L, H, r, sigma, p, g0 = (data[x] for x in ("L", "H", "r", "sigma", "p", "g0"))
    if not 0 <= k <= r:
        raise ValueError("Require 0<=k<=r.")
    f2, z2 = divmod(2 * H, L)
    f3, z3 = divmod(3 * H, L)
    q = (r - k - p * f2 - f3, 3 * f2 - 2 * f3)
    types = sorted([(L - z2 if z2 else L, (p, -3) if z2 else (0, 0), 2),
                    (L - z3 if z3 else L, (1, 2) if z3 else (0, 0), 3)])
    (e1, c1, type1), (e2, c2, type2) = types
    ctotal = add(c1, c2)
    one = (1, 0)
    rows = [
        ("q<=0", [scale(-1, q)], (0, 0)),
        ("1<=q<=c1", [sub(q, one), sub(c1, q)], scale(e1, q)),
        ("c1<q<=c1+c2", [sub(sub(q, c1), one), sub(ctotal, q)],
         add(scale(e1, c1), scale(e2, sub(q, c1)))),
        ("q>c1+c2", [sub(sub(q, ctotal), one)],
         add(add(scale(e1, c1), scale(e2, c2)), scale(L, sub(q, ctotal)))),
    ]
    regions = []
    for name, conditions, cost in rows:
        inequalities = conditions + [sub((sigma, 0), cost)]
        interval = integer_interval(inequalities, (g0 - 1) // 2)
        regions.append({"region": name, "q_affine": list(q),
                        "small_count_affine": list(c1), "large_count_affine": list(c2),
                        "small_dimension": type1, "large_dimension": type2,
                        "minimum_cost_affine": list(cost),
                        "inequalities_A_plus_Bj_nonnegative": [list(x) for x in inequalities],
                        "feasible_integer_j_interval": interval})
    return {"a": a, "m": m, "k": k,
            "j_parameterization": "G=1+2j,D=(a-3)/2-3j",
            "regions": regions,
            "dimension_budget_feasible": any(x["feasible_integer_j_interval"] is not None for x in regions),
            "scope": "Exact elimination for the necessary numerical budget; not a geometric sufficiency theorem."}


def perfect_minimum_mixed(a, m):
    data = critical(a, m)
    if data["sigma"]:
        raise ValueError("This formula is for perfect sigma=0 only.")
    r, p, d0, g0 = (data[x] for x in ("r", "p", "d0", "g0"))
    f2, f3 = (2 * r) // a, (3 * r) // a
    return r - max(p * f2 + f3, d0 * f2 + g0 * f3)
