#!/usr/bin/env python3
"""Literal checks of the proved cells and actual cyclic mixed supports.

All integer factors are fixed before choosing a prime. No rank retries.
Only small ranks/hashes are saved, not matrices or elimination caches.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
from random import Random

import numpy as np


def rank_mod(matrix: np.ndarray, prime: int) -> int:
    work = matrix.copy() % prime
    pivot = 0
    for column in range(work.shape[1]):
        nz = np.flatnonzero(work[pivot:, column])
        if not len(nz):
            continue
        row = pivot + int(nz[0])
        work[[pivot, row]] = work[[row, pivot]]
        work[pivot, column:] = work[pivot, column:] * pow(int(work[pivot, column]), -1, prime) % prime
        work[pivot + 1:, column:] = (work[pivot + 1:, column:] -
            work[pivot + 1:, column, None] * work[pivot, column:]) % prime
        pivot += 1
        if pivot == work.shape[0]:
            break
    return pivot


def kernel_mod(matrix: np.ndarray, prime: int) -> np.ndarray:
    work = matrix.copy() % prime
    pivots = []
    row = 0
    for col in range(work.shape[1]):
        nz = np.flatnonzero(work[row:, col])
        if not len(nz):
            continue
        chosen = row + int(nz[0])
        work[[row, chosen]] = work[[chosen, row]]
        work[row, col:] = work[row, col:] * pow(int(work[row, col]), -1, prime) % prime
        coeff = work[:, col].copy()
        coeff[row] = 0
        work[:, col:] = (work[:, col:] - coeff[:, None] * work[row, col:]) % prime
        pivots.append(col)
        row += 1
        if row == work.shape[0]:
            break
    free = [col for col in range(work.shape[1]) if col not in set(pivots)]
    basis = np.zeros((work.shape[1], len(free)), dtype=np.int64)
    basis[free, np.arange(len(free))] = 1
    if pivots:
        basis[np.array(pivots)[:, None], np.arange(len(free))] = -work[:len(pivots), free] % prime
    assert np.all((matrix @ basis) % prime == 0)
    return basis


def digest(points: list[dict]) -> str:
    payload = [{k: v.tolist() if isinstance(v, np.ndarray) else v for k, v in point.items()}
               for point in points]
    return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def tangent_matrix(points: list[dict], a: int, b: int, c: int,
                   include_long, project_first=None) -> np.ndarray:
    columns = []
    for point in points:
        x = point["x"] if project_first is None else project_first(point["x"])
        y, z = point["y"], point["z"]
        for i in range(a):
            tensor = np.zeros((a, b, c), dtype=np.int64)
            tensor[i, :, :] = np.outer(y, z)
            columns.append(tensor.ravel())
        if include_long(point):
            for j in range(b):
                tensor = np.zeros((a, b, c), dtype=np.int64)
                tensor[:, j, :] = np.outer(x, z)
                columns.append(tensor.ravel())
            for ell in range(c):
                tensor = np.zeros((a, b, c), dtype=np.int64)
                tensor[:, :, ell] = np.outer(x, y)
                columns.append(tensor.ravel())
    return np.array(columns, dtype=np.int64).T


def cell_points(b: int) -> list[dict]:
    s, c = b // 2, 2 * b + 2
    rng = Random(20261208 + b)
    result = []
    for cell in range(b + 1):
        z0, z1 = np.zeros(c, dtype=np.int64), np.zeros(c, dtype=np.int64)
        z0[2 * cell], z1[2 * cell + 1] = 1, 1
        if cell < b:
            specs = [([1, cell + 1, 0, 0], z0, "U"),
                     ([0, 0, 1, b + 1 + cell], z1, "V")]
        else:
            specs = [([0, 0, 1, 2 * b + 1], z0, "V"),
                     ([1, 0, 1, 0], z1, "mixed")]
        specs += [([0, 0, 0, 0], z0 + z1, "radial") for _ in range(s - 2)]
        for x, z, kind in specs:
            y = np.array([rng.randrange(1, 98) for _ in range(b)], dtype=np.int64)
            result.append({"x": np.array(x, dtype=np.int64), "y": y, "z": z.copy(), "kind": kind})
    assert len(result) == b * (b + 1) // 2
    assert sum(p["kind"] == "U" for p in result) == b
    assert sum(p["kind"] == "V" for p in result) == b + 1
    return result


def check_cells(b: int, prime: int, points: list[dict]) -> dict:
    c, r = 2 * b + 2, b * (b + 1) // 2
    partial = tangent_matrix(points, 4, b, c, lambda p: p["kind"] in ("U", "V"))
    final = tangent_matrix(points, 4, b, c, lambda p: p["kind"] != "radial")
    partial_rank, final_rank = rank_mod(partial, prime), rank_mod(final, prime)
    assert partial_rank == 4 * b * c - (4 * b + 1)
    assert final_rank == 4 * b * c - (b + 1)
    return {"b": b, "c": c, "r": r, "prime": prime,
            "partial_rank": partial_rank, "final_rank": final_rank,
            "mixed_increment": final_rank - partial_rank,
            "final_corank": b + 1, "integer_factors_sha256": digest(points), "retries": 0}


def cycle_points(b: int) -> list[dict]:
    s, c = b // 2, 2 * b + 2
    rng = Random(831701 + b)
    result = []
    for group in range(s):
        for _ in range(b):
            x = np.zeros(b, dtype=np.int64)
            x[2 * group:2 * group + 2] = [rng.randrange(1, 98), rng.randrange(1, 98)]
            y = np.array([rng.randrange(1, 98) for _ in range(b)], dtype=np.int64)
            z = np.array([rng.randrange(1, 98) for _ in range(c)], dtype=np.int64)
            result.append({"x": x, "y": y, "z": z, "group": group, "mixed": -1})
    for label in range(s):
        x = np.zeros(b, dtype=np.int64)
        for group in ((label - 1) % s, label):
            x[2 * group:2 * group + 2] = [rng.randrange(1, 98), rng.randrange(1, 98)]
        y = np.array([rng.randrange(1, 98) for _ in range(b)], dtype=np.int64)
        z = np.array([rng.randrange(1, 98) for _ in range(c)], dtype=np.int64)
        result.append({"x": x, "y": y, "z": z, "group": -1, "mixed": label})
    assert len(result) == b * (b + 1) // 2
    return result


def evaluation(kernel: np.ndarray, point: dict, group: int, b: int, c: int, prime: int) -> np.ndarray:
    covectors = kernel.reshape(2, b, c, kernel.shape[1])
    x = point["x"][2 * group:2 * group + 2]
    matrix = np.einsum("i,ijlk->jlk", x, covectors) % prime
    first = np.einsum("jlk,l->jk", matrix, point["z"]) % prime
    second = np.einsum("jlk,j->lk", matrix, point["y"]) % prime
    return np.vstack((first, second))


def check_cycle(b: int, prime: int, points: list[dict]) -> dict:
    s, c = b // 2, 2 * b + 2
    mixed = {p["mixed"]: p for p in points if p["mixed"] >= 0}
    aa, bb, ker_a, ker_b = [], [], [], []
    local_dimensions = []
    for group in range(s):
        partial = tangent_matrix(points, 2, b, c,
            lambda p, group=group: p["group"] == group,
            lambda x, group=group: x[2 * group:2 * group + 2])
        kk = kernel_mod(partial.T, prime)
        assert kk.shape[1] == 3 * b
        local_dimensions.append(kk.shape[1])
        one = evaluation(kk, mixed[group], group, b, c, prime)
        two = evaluation(kk, mixed[(group + 1) % s], group, b, c, prime)
        assert rank_mod(one, prime) == rank_mod(two, prime) == 2 * b - 1
        assert rank_mod(np.vstack((one, two)), prime) == 3 * b
        aa.append(one)
        bb.append(two)
        ker_a.append(kernel_mod(one, prime))
        ker_b.append(kernel_mod(two, prime))
    complementary_ranks = []
    for group in range(s):
        prev = (group - 1) % s
        first = np.hstack((bb[prev], (aa[group] @ ker_b[group]) % prime))
        second = np.hstack((aa[group], (bb[prev] @ ker_a[prev]) % prime))
        ranks = [rank_mod(first, prime), rank_mod(second, prime)]
        assert ranks == [3 * b, 3 * b]
        complementary_ranks.append(ranks)
    # A prescribed scalar; its validity is checked, never retried.
    scaled = [{k: v.copy() if isinstance(v, np.ndarray) else v for k, v in p.items()} for p in points]
    for point in scaled:
        if point["mixed"] == 0:
            point["x"][2 * (s - 1):2 * s] *= 2
    final = tangent_matrix(scaled, b, b, c, lambda p: True)
    full_rank = rank_mod(final, prime)
    assert full_rank == b * b * c
    return {"a": b, "b": b, "c": c, "r": len(points), "k": s, "prime": prime,
            "local_conormal_dimensions": local_dimensions,
            "complementary_image_ranks": complementary_ranks,
            "fixed_scalar": 2, "full_original_rank": full_rank,
            "base_integer_factors_sha256": digest(points),
            "scaled_integer_factors_sha256": digest(scaled), "retries": 0}


def main() -> None:
    report = {"scope": "finite literal controls of uniform paper proof", "cells": [], "cycles": []}
    for b in (6, 8):
        cells, cycles = cell_points(b), cycle_points(b)
        for prime in (1009, 1013):
            cell = check_cells(b, prime, cells)
            report["cells"].append(cell)
            print(json.dumps({"cell": cell}), flush=True)
            cycle = check_cycle(b, prime, cycles)
            report["cycles"].append(cycle)
            print(json.dumps({"cycle": cycle}), flush=True)
    report["all_passed"] = True
    report["geometric_lean_proof"] = False
    out = Path(__file__).with_name("VERIFICATION.json")
    out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"all_passed": True, "cell_checks": len(report["cells"]),
                      "cycle_checks": len(report["cycles"]), "out": str(out)}), flush=True)


if __name__ == "__main__":
    main()
