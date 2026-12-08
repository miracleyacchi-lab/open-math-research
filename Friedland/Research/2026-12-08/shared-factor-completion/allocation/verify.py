#!/usr/bin/env python3
"""Small exact regressions; no claim of uniform mixed-map sufficiency."""
from __future__ import annotations

import argparse
import hashlib
import json
from math import isqrt
from pathlib import Path
from random import Random


def ceildiv(n: int, d: int) -> int:
    return -(-n // d)


def f1(b: int, c: int, r: int, t: int) -> int:
    return max(0, max(b - t, 0) * max(c - t, 0) - (r - t))


def f2(b: int, c: int, r: int, t: int) -> int:
    e = r - t
    if t == 0:
        return 2 * max(0, b * c - e)
    if t == 1:
        return max(0, (b - 1) * (c - 1) - e) + max(0, b * c - 1 - e)
    if t <= b:
        return max(0, 2 * b * c - t * (b + c) - 2 * e)
    if t >= min(c, 2 * b):
        return 0
    n = 2 * b - t
    if n == 1:
        return max(0, c - t - e)
    return max(0, n * (c - t) - 2 * e)


def lower_root_ceiling(s: int, constant: int) -> int:
    delta = s * s - 4 * constant
    assert delta >= 0
    return (s - isqrt(delta) + 1) // 2


def thresholds(b: int, c: int, r: int) -> tuple[int, int]:
    h, ell = b * c - r, b + c - 2
    one = lower_root_ceiling(b + c - 1, h)
    q = ceildiv(2 * h, ell)
    two = max(2, q) if q <= b else lower_root_ceiling(2 * b + c - 2, 2 * h)
    return one, two


def arithmetic_controls() -> dict:
    count = perfect = success = overmarked = axis_checks = permuted_success = 0
    for a in range(3, 11):
        for b in range(a, a + 4):
            for c in range(b, min((a - 1) * (b - 1), b + 20) + 1):
                d = a + b + c - 2
                r = ceildiv(a * b * c, d)
                assert c < r < b * c
                direct_one = next(t for t in range(r + 1) if f1(b, c, r, t) == 0)
                direct_two = next(t for t in range(r + 1) if f2(b, c, r, t) == 0)
                one, two = thresholds(b, c, r)
                assert (one, two) == (direct_one, direct_two), (a, b, c, r)
                assert two <= 2 * one
                all_costs = [s * two + (a - 2 * s) * one for s in range(a // 2 + 1)]
                optimum = (a // 2) * two + (a % 2) * one
                assert min(all_costs) == optimum
                axis_costs = []
                for dim, p, qlong in ((a, b, c), (b, a, c), (c, a, b)):
                    assert qlong < r < p * qlong
                    tau_one, tau_two = thresholds(p, qlong, r)
                    assert tau_one == next(t for t in range(r + 1) if f1(p, qlong, r, t) == 0)
                    assert tau_two == next(t for t in range(r + 1) if f2(p, qlong, r, t) == 0)
                    axis_cost = (dim // 2) * tau_two + (dim % 2) * tau_one
                    axis_costs.append(axis_cost)
                    if r * d == a * b * c:
                        axis_predicted = dim % 2 == 0 and (2 * r) % dim == 0 and qlong <= dim + p - 2
                        assert (axis_cost <= r) == axis_predicted
                    axis_checks += 1
                if r * d == a * b * c:
                    perfect += 1
                    predicted = a % 2 == 0 and (2 * r) % a == 0 and c <= a + b - 2
                    assert (optimum <= r) == predicted, (a, b, c, r)
                    success += predicted
                    overmarked += a % 2 == 0 and (2 * r) % a == 0 and c > a + b - 2
                    permuted = (c % 2 == 0 and (2 * r) % c == 0) or (
                        c <= a + b - 2 and ((a % 2 == 0 and (2 * r) % a == 0) or
                                           (b % 2 == 0 and (2 * r) % b == 0)))
                    assert (min(axis_costs) <= r) == permuted
                    permuted_success += permuted
                count += 1
    return {"critical_formats": count, "perfect_formats": perfect,
            "perfect_pure_successes": success,
            "perfect_divisible_overmarked_failures": overmarked,
            "axis_threshold_checks": axis_checks,
            "perfect_axis_permuted_successes": permuted_success}


def arbitrary_block_dp(b: int) -> list[int]:
    """Minimize actual partial corank over all 1/2 partitions and counts."""
    a, c, r = b, 2 * b + 2, b * (b + 1) // 2
    infinity = a * b * c + 1
    dp = [[infinity] * (r + 1) for _ in range(a + 1)]
    dp[0][0] = 0
    for used in range(1, a + 1):
        for dim, local in ((1, f1), (2, f2)):
            if dim > used:
                continue
            costs = [local(b, c, r, t) for t in range(r + 1)]
            for points in range(r + 1):
                dp[used][points] = min(dp[used][points], min(
                    dp[used - dim][points - t] + costs[t]
                    for t in range(points + 1)))
    return dp[a]


def family_controls() -> list[dict]:
    result = []
    for b in (6, 8, 12):
        s, c, r = b // 2, 2 * b + 2, b * (b + 1) // 2
        assert c <= (b - 1) ** 2
        dp = arbitrary_block_dp(b)
        for t in range(r + 1):
            expected = 3 * b * (b + 1 - t) if t <= b else b + 1 if t == b + 1 else 0
            assert f2(b, c, r, t) == expected
        for k in range(r + 1):
            expected = r + (2 * b - 1) * k if k <= s else 3 * b * k
            assert dp[r - k] == expected, (b, k, dp[r - k], expected)
            assert (dp[r - k] <= 3 * b * k) == (k >= s)
        result.append({"a": b, "b": b, "c": c, "r": r,
                       "all_mixed_counts_checked": r + 1,
                       "minimum_numerically_feasible_k": s})
    return result


def modular_rank(matrix, prime: int) -> int:
    import numpy as np
    work = matrix.copy() % prime
    pivot = 0
    for column in range(work.shape[1]):
        nz = np.flatnonzero(work[pivot:, column])
        if not len(nz):
            continue
        row = pivot + int(nz[0])
        work[[pivot, row]] = work[[row, pivot]]
        work[pivot, column:] = work[pivot, column:] * pow(int(work[pivot, column]), -1, prime) % prime
        if pivot + 1 < work.shape[0]:
            work[pivot + 1:, column:] = (work[pivot + 1:, column:] -
                work[pivot + 1:, column, None] * work[pivot, column:]) % prime
        pivot += 1
        if pivot == work.shape[0]:
            return pivot
    return pivot


def original_jacobian_control(k: int, prime: int) -> dict:
    import numpy as np
    b, a, c, s, r = 6, 6, 14, 3, 21
    rng = Random(418 + b + k)
    n = r - k
    counts = [n // s + (group < n % s) for group in range(s)]
    xs = []
    for group, count in enumerate(counts):
        for _ in range(count):
            x = np.zeros(a, dtype=np.int64)
            x[2 * group:2 * group + 2] = [rng.randrange(1, prime), rng.randrange(1, prime)]
            xs.append(x)
    for _ in range(k):
        xs.append(np.array([rng.randrange(1, prime) for _ in range(a)], dtype=np.int64))
    matrix = np.zeros((a * b * c, r * (a + b + c)), dtype=np.int64)
    factors = []
    partial_columns = []
    pos = 0
    for label, x in enumerate(xs):
        y = np.array([rng.randrange(1, prime) for _ in range(b)], dtype=np.int64)
        z = np.array([rng.randrange(1, prime) for _ in range(c)], dtype=np.int64)
        factors.append([x.tolist(), y.tolist(), z.tolist()])
        for i in range(a):
            matrix[i * b * c:(i + 1) * b * c, pos] = np.outer(y, z).ravel() % prime
            partial_columns.append(pos)
            pos += 1
        for j in range(b):
            w = np.zeros((a, b, c), dtype=np.int64)
            w[:, j, :] = np.outer(x, z) % prime
            matrix[:, pos] = w.ravel()
            if label < n:
                partial_columns.append(pos)
            pos += 1
        for ell in range(c):
            w = np.zeros((a, b, c), dtype=np.int64)
            w[:, :, ell] = np.outer(x, y) % prime
            matrix[:, pos] = w.ravel()
            if label < n:
                partial_columns.append(pos)
            pos += 1
    rank = modular_rank(matrix, prime)
    partial_rank = modular_rank(matrix[:, partial_columns], prime)
    expected_partial = a * b * c - (r + (2 * b - 1) * k)
    bound = a * b * c - (b + 1) * (s - k)
    assert partial_rank == expected_partial, (k, prime, partial_rank)
    assert rank == bound, (k, prime, rank, bound)
    digest = hashlib.sha256(json.dumps(factors, separators=(",", ":")).encode()).hexdigest()
    return {"a": a, "b": b, "c": c, "r": r, "k": k,
            "pure_counts": counts, "prime": prime, "rank": rank,
            "partial_rank": partial_rank, "proved_upper_bound": bound,
            "factors_sha256": digest, "seed": 418 + b + k, "retries": 0}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--skip-matrices", action="store_true")
    parser.add_argument("--out", type=Path, default=Path(__file__).with_name("VERIFICATION.json"))
    args = parser.parse_args()
    report = {"status": "exact arithmetic and finite regression checks only",
              "arithmetic": arithmetic_controls(), "family": family_controls(),
              "matrices": []}
    if not args.skip_matrices:
        for prime in (1009, 1013):
            for k in range(4):
                row = original_jacobian_control(k, prime)
                report["matrices"].append(row)
                print(json.dumps(row), flush=True)
    report["uniform_mixed_sufficiency_proved"] = False
    report["geometric_lean_formalization"] = False
    args.out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"arithmetic": report["arithmetic"],
                      "family_controls": len(report["family"]),
                      "matrix_controls": len(report["matrices"]),
                      "out": str(args.out)}), flush=True)


if __name__ == "__main__":
    main()
