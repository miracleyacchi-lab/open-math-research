#!/usr/bin/env python3
"""Exact fixed-base certificates and the symbolic two-column growth tile.

The general result uses the proved growth/cluster reduction, not extrapolation
from these three bases. Factor generation is identical at both primes.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
from random import Random

import numpy as np


def rank_certificate(matrix: np.ndarray, prime: int) -> dict:
    work = matrix.copy() % prime
    pivot = 0
    determinant = 1
    columns = []
    for column in range(work.shape[1]):
        nz = np.flatnonzero(work[pivot:, column])
        if not len(nz):
            continue
        row = pivot + int(nz[0])
        if row != pivot:
            work[[pivot, row]] = work[[row, pivot]]
            determinant = -determinant % prime
        value = int(work[pivot, column])
        determinant = determinant * value % prime
        work[pivot, column:] = work[pivot, column:] * pow(value, -1, prime) % prime
        work[pivot + 1:, column:] = (work[pivot + 1:, column:] -
            work[pivot + 1:, column, None] * work[pivot, column:]) % prime
        columns.append(column)
        pivot += 1
        if pivot == work.shape[0]:
            break
    return {"rank": pivot,
            "selected_full_row_minor_determinant_mod_prime": determinant if pivot == work.shape[0] else None,
            "pivot_columns_sha256": hashlib.sha256(json.dumps(columns, separators=(",", ":")).encode()).hexdigest()}


def core_factors(a: int) -> tuple[list, list]:
    """The published core generator, extended only to the third fixed base."""
    s, b, c = a // 2, 2 * a - 1, 3
    rng = Random(351277 + a)
    def vector(d):
        return [rng.randrange(1, 98) for _ in range(d)]
    points, kinds = [], []
    for group in range(s):
        for label in range(b):
            x = [0] * a
            x[2 * group:2 * group + 2] = [1, label + 1]
            points.append((x, vector(b), vector(c) if label == b - 1 else [0, 0, 0]))
            kinds.append("pure_full" if label == b - 1 else "C_only")
    for label in range(s):
        x = [0] * a
        for group in sorted({(label + j) % s for j in range(3)}):
            x[2 * group:2 * group + 2] = vector(2)
        points.append((x, vector(b), vector(c)))
        kinds.append("mixed_full")
    assert len(points) == a * a
    return points, kinds


def core_matrix(a: int, points: list, kinds: list, mixed_long: bool) -> np.ndarray:
    b, c = 2 * a - 1, 3
    cols = []
    for (xx, yy, zz), kind in zip(points, kinds):
        x, y, z = map(lambda v: np.array(v, dtype=np.int64), (xx, yy, zz))
        if kind != "C_only":
            for i in range(a):
                column = np.zeros((a, b, c), dtype=np.int64)
                column[i] = np.outer(y, z)
                cols.append(column.ravel())
        take_long = kind != "mixed_full" or mixed_long
        if take_long and kind != "C_only":
            for j in range(b):
                column = np.zeros((a, b, c), dtype=np.int64)
                column[:, j, :] = np.outer(x, z)
                cols.append(column.ravel())
        if take_long:
            for k in range(c):
                column = np.zeros((a, b, c), dtype=np.int64)
                column[:, :, k] = np.outer(x, y)
                cols.append(column.ravel())
    return np.array(cols, dtype=np.int64).T


def growth_tile(width: int = 2) -> np.ndarray:
    assert width in (2, 4)
    a, b, c = 2, width, 3
    columns = []
    # One new C-only pair (-j,1) tensor f_j per new B coordinate.
    for j in range(width):
        for k in range(3):
            tensor = np.zeros((a, b, c), dtype=np.int64)
            tensor[:, j, k] = [-j, 1]
            columns.append(tensor.ravel())
    # The old pure and matched mixed full labels provide their B arms.
    for x, k in (([1, 0], 0), ([1, 1], 1)):
        for j in range(width):
            tensor = np.zeros((a, b, c), dtype=np.int64)
            tensor[:, j, k] = x
            columns.append(tensor.ravel())
    # Each shared external label supplies both first-coordinate arms.
    for first in range(0, width, 2):
        for i in range(2):
            tensor = np.zeros((a, b, c), dtype=np.int64)
            tensor[i, first:first + 2, 2] = 1
            columns.append(tensor.ravel())
    result = np.array(columns, dtype=np.int64).T
    assert result.shape == (6 * width, 6 * width)
    return result


def main() -> None:
    import sympy as sp
    tile = growth_tile(2)
    det = int(sp.Matrix(tile.tolist()).det())
    assert abs(det) == 2
    det_four = int(sp.Matrix(growth_tile(4).tolist()).det())
    assert abs(det_four) == 24
    checks = []
    for a in (6, 8, 10):
        points, kinds = core_factors(a)
        digest = hashlib.sha256(json.dumps(points, separators=(",", ":")).encode()).hexdigest()
        full = core_matrix(a, points, kinds, True)
        partial = core_matrix(a, points, kinds, False)
        ambient = 3 * a * (2 * a - 1)
        for prime in (1009, 1013):
            full_result = rank_certificate(full, prime)
            partial_result = rank_certificate(partial, prime)
            assert full_result["rank"] == ambient
            assert partial_result["rank"] == ambient - a * a
            row = {"cluster_planes": a // 2, "a": a, "b": 2 * a - 1, "c": 3,
                   "full_points": a, "C_only_pairs": a * (a - 1), "prime": prime,
                   "ambient": ambient, "partial_rank": partial_result["rank"],
                   "integer_factors_sha256": digest, **full_result, "retries": 0}
            checks.append(row)
            print(json.dumps(row), flush=True)
    result = {"scope": "three fixed bases for the proved growth/cluster theorem",
              "growth_tile_shape": list(tile.shape), "growth_tile_integer_determinant": det,
              "four_column_tile_integer_determinant": det_four,
              "same_integer_factors_at_both_primes": True, "rank_based_retries": 0,
              "base_checks": checks, "all_passed": True,
              "single_large_consecutive_cycle_proved": False,
              "full_Friedland_conjecture_proved": False}
    path = Path(__file__).with_name("VERIFICATION.json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"growth_tile_determinant": det, "base_checks": len(checks), "out": str(path)}), flush=True)


if __name__ == "__main__":
    main()
