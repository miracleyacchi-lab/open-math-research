"""Named exact arithmetic controls, with an independent small allocation DP.

This is not a scan of the original parameter range.  The direct references
enumerate only the finitely many splits of the listed named inputs.
"""
from math import gcd
from pathlib import Path
import argparse
import json
from rounding import (critical, independent_profile, local_range,
                      mixed_cost, mixed_intervals, perfect_minimum_mixed)


NAMED = ((9, 9), (9, 10), (11, 12), (9, 28), (11, 45),
         (13, 66), (15, 91), (47, 565))


def reference_min_cost(a, m):
    p = critical(a, m)
    costs = []
    # This direct ceiling reference does not use the optimizer table.
    t2 = (p["H"] + p["h"] - 1) // p["h"]
    t3 = (3 * p["H"] + p["L"] - 1) // p["L"]
    for G in range(1, a // 3 + 1, 2):
        D = (a - 3 * G) // 2
        costs.append((D * t2 + G * t3, D, G))
    return min(cost[0] for cost in costs)


def independent_dp_oversaturation(a, m, D, G, k):
    p = critical(a, m)
    total = p["r"] - k
    infinity = (p["L"] * (total + 1) + a * p["H"]) * (a + 1)
    dp = [0] + [infinity] * total
    for dimension in [2] * D + [3] * G:
        after = [infinity] * (total + 1)
        for used, cost in enumerate(dp):
            if cost == infinity:
                continue
            for own in range(total - used + 1):
                candidate = cost + max(0, p["L"] * own - dimension * p["H"])
                if candidate < after[used + own]:
                    after[used + own] = candidate
        dp = after
    return dp[total]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("VERIFICATION.json"))
    args = parser.parse_args()
    profiles = []
    for a, m in NAMED:
        p = independent_profile(a, m)
        assert p["minimum_pure_cost"] == reference_min_cost(a, m)
        assert p["positive_cost_deficit"] <= p["uniform_deficit_bound"]
        gate = local_range(a, m)
        assert all(gate[key] for key in ("r_lower_bound_holds", "r_upper_bound_holds",
                   "t3_above_width", "n_at_least_three", "parity_upper_bound_holds",
                   "local_width_holds", "external_count_nonnegative",
                   "pair_floor_and_ceiling_range_holds", "floor_n_at_least_three",
                   "floor_local_width_holds"))
        profiles.append({"profile": p, "critical_local_range": gate})
    # Perfect known family: pure cost deficit 1, but mixed requirements grow.
    family = []
    for a in (9, 11, 13, 15):
        m = (a - 1) * (a - 2) // 2
        expected_r = (a - 1) ** 2 * (a - 2) // 4
        p = independent_profile(a, m)
        assert p["r"] == expected_r and p["sigma"] == 0
        assert gcd(a, m - 1) == a and gcd(a, expected_r) == 1
        assert p["signed_cost_deficit"] == 1
        minimum = perfect_minimum_mixed(a, m)
        assert minimum == (a - 1) // 2 - p["g0"]
        family.append({"a": a, "m": m, "r": expected_r,
                       "pure_cost_deficit": 1, "minimum_numerical_mixed_count": minimum})
    sharp = []
    for j in (0, 1):
        u, v = 6 * j + 5, 10 * j + 9
        a = u * v + 2
        m = (a * (u * u - 1) + 2) // 2
        expected_r = ((a * u - v) // 2) ** 2
        p = independent_profile(a, m)
        assert p["r"] == expected_r and p["sigma"] == 0
        assert p["critical_residue"] == (a + v * v) // 4
        assert p["signed_cost_deficit"] == 20 * j * j + 33 * j + 15
        sharp.append({"j": j, "a": a, "m": m, "r": expected_r,
                      "pure_cost_deficit": p["signed_cost_deficit"]})
    dp_checks, interval_checks = [], []
    for a, m in ((9, 9), (9, 10), (11, 12)):
        p = critical(a, m)
        for k in (0, 1, 2, 3):
            eliminated = mixed_intervals(a, m, k)
            intervals = [z["feasible_integer_j_interval"] for z in eliminated["regions"]
                         if z["feasible_integer_j_interval"] is not None]
            direct_feasible = []
            for j in range((p["g0"] - 1) // 2 + 1):
                G, D = 1 + 2 * j, p["p"] - 3 * j
                direct = independent_dp_oversaturation(a, m, D, G, k)
                closed = mixed_cost(a, m, G, k)
                assert direct == closed["minimum_oversaturation"]
                feasible = direct <= p["sigma"]
                assert feasible == any(lo <= j <= hi for lo, hi in intervals)
                direct_feasible.append(feasible)
                dp_checks.append({"a": a, "m": m, "D": D, "G": G, "k": k,
                                  "independent_DP_minimum": direct,
                                  "closed_minimum": closed["minimum_oversaturation"],
                                  "dimension_budget_feasible": feasible})
            assert eliminated["dimension_budget_feasible"] == any(direct_feasible)
            interval_checks.append(eliminated)
    result = {"status": "PASS", "named_original_formats": len(NAMED),
              "perfect_family_controls": family, "sharp_deficit_family_controls": sharp,
              "independent_DP_checks": len(dp_checks),
              "four_interval_elimination_checks": len(interval_checks),
              "profiles": profiles, "DP_results": dp_checks,
              "interval_results": interval_checks,
              "scope": "Exact arithmetic and independent small pure-allocation DP controls. No original tensor matrix or mixed-map independence is inferred."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: {len(NAMED)} named critical profiles, {len(dp_checks)} independent DP comparisons, "
          f"{len(interval_checks)} four-interval gates")


if __name__ == "__main__":
    main()
