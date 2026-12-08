"""Literal controls for first stripes beyond the common reserve.

All source forms have both long covectors reserved. Their first covectors
include directions outside ann(X); no X alpha = 0 shortcut is used for
those columns. Results are finite modular certificates, not by themselves
an all-dimensional detector theorem.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import sys

import numpy as np
import sympy as S

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SOURCE = (HERE.parents[1] / "linear-surplus-and-attainable-kernel-jets"
          / "nu3/experiment_pair_gadget.py")
spec = importlib.util.spec_from_file_location("pinned_literal_nu3", SOURCE)
raw = importlib.util.module_from_spec(spec)
spec.loader.exec_module(raw)
P = raw.P


def rational_kernel(matrix):
    """Exact rational first reserve, then its reduction modulo P."""
    exact = S.Matrix.hstack(*S.Matrix(matrix.tolist()).nullspace())
    assert S.Matrix(matrix.tolist()) * exact == S.zeros(matrix.shape[0], exact.cols)
    mod = np.asarray([
        [int(x.p) * pow(int(x.q), -1, P) % P for x in row]
        for row in exact.tolist()
    ], dtype=np.int64)
    assert not np.any(matrix @ mod % P)
    return mod


def core_equations(X, ym, zm, U, b, c):
    """All three original core tangent arms, evaluated on each source."""
    k, a = X.shape
    h = ym.shape[1]
    xu = X @ U % P
    first = np.einsum("ij,m->mij", U, ym[:, b] * zm[:, c]) % P
    second = np.einsum("mj,b,m->mbj", xu, np.eye(h, dtype=np.int64)[b], zm[:, c]) % P
    third = np.einsum("mj,c,m->mcj", xu, np.eye(h, dtype=np.int64)[c], ym[:, b]) % P
    assert first.shape == (k, a, U.shape[1])
    assert second.shape == third.shape == (k, h, U.shape[1])
    counts = [int(np.count_nonzero(t)) for t in (first, second, third)]
    assert counts == [0, 0, 0]
    return {"first_arm_nonzero_entries": counts[0],
            "second_arm_nonzero_entries": counts[1],
            "third_arm_nonzero_entries": counts[2]}


def modular_det(square):
    a = np.asarray(square, dtype=np.int64).copy() % P
    assert a.shape[0] == a.shape[1]
    det = 1
    for j in range(len(a)):
        nz = np.flatnonzero(a[j:, j])
        if not len(nz):
            return 0
        pivot = j + int(nz[0])
        if pivot != j:
            a[[j, pivot]] = a[[pivot, j]]
            det = -det
        v = int(a[j, j])
        det = det * v % P
        row = a[j, j:] * pow(v, -1, P) % P
        a[j + 1:, j:] = (
            a[j + 1:, j:] - a[j + 1:, j, None] * row[None, :]
        ) % P
    return int(det % P)


def reduced_matrix(a, X, tags, U, nodes, b=0, c=1):
    """Independent four-special-vector presentation; used in no-overflow cells."""
    L = (a + 1) // 2
    k = len(tags)
    result = np.zeros((a + 4 * k, 4 * a), dtype=np.int64)
    result[:a, :a] = np.eye(a, dtype=np.int64)
    for i, t in enumerate(nodes):
        result[i, a + i] = pow(int(t), L, P)
        result[i, 2 * a + i] = -pow(int(t), 3, P) % P
        result[i, 3 * a + i] = -pow(int(t), 2, P) % P
    for mu, e in enumerate(tags):
        r = a + 4 * mu
        result[r, e * a:(e + 1) * a] = X[mu] % P
        result[r + 1, e * a:(e + 1) * a] = X[mu] * nodes % P
        result[r + 2, (e + 2) * a:(e + 3) * a] = X[mu] % P
        result[r + 3, (e + 2) * a:(e + 3) * a] = X[mu] * (nodes * nodes % P) % P
    # Y has degree L+b; Z has degree 3+c. For these chosen cells
    # b=0 and c=1 yields scalar coefficient one, degree L+2.
    ell = 3 + c
    coefficient = (ell + b % 2) // 2 - 1
    n = L + b + ell - 2
    assert b + ell <= (a - 1) // 2
    source = np.zeros((a + 4 * k, U.shape[1]), dtype=np.int64)
    source[:a] = coefficient * np.asarray(
        [pow(int(t), n, P) for t in nodes], dtype=np.int64
    )[:, None] * U % P
    return result, source


def check_literal(name, a, gamma, X, tags, U, nodes, expected_response,
                  b=0, c=1, recipe=None):
    assert a % 2 == 1 and a >= 11
    assert 4 * len(tags) == 3 * a + gamma
    h = (a + 1) // 2
    rho = h - 2
    ym = np.zeros((len(tags), h), dtype=np.int64)
    for j, e in enumerate(tags):
        ym[j, rho + e] = 1
    zm = ym.copy()
    source_rank = raw.rank(U)
    assert source_rank == gamma
    reserve_dim = a - raw.rank(X)
    star_reserve = raw.kernel(X[np.asarray(tags) == 0])
    assert raw.rank(np.column_stack((U, star_reserve))) == gamma
    outside_rank = raw.rank(X @ U % P)
    assert outside_rank > 0, "This continuation must test non-annihilator first directions."
    assert outside_rank == gamma - reserve_dim
    core = core_equations(X, ym, zm, U, b, c)
    H, B, meta = raw.literal(
        a, X, ym, zm, True, [(U[:, j], b, c) for j in range(gamma)], nodes
    )
    assert meta["nonzero_core_tail_corrections"] == 0
    homogeneous_rank = raw.rank(H)
    augmented = np.column_stack((H, B))
    augmented_rank = raw.rank(augmented)
    assert homogeneous_rank == 3 * a
    assert augmented_rank - homogeneous_rank == expected_response
    reduced, response = reduced_matrix(a, X, tags, U, nodes, b, c)
    assert raw.rank(reduced) == 4 * a
    reduced_rank = raw.rank(np.column_stack((reduced, response)))
    assert reduced_rank == augmented_rank + a
    determinant = modular_det(augmented)
    assert (determinant != 0) == (expected_response == gamma)
    return {
        "name": name, "a": a, "gamma": gamma, "prime": P,
        "epsilon": (3 * a + gamma) % 8,
        "marks": len(tags), "common_reserve_dimension": reserve_dim,
        "first_source_dimension": source_rank,
        "outside_first_direction_rank": outside_rank,
        "source_contains_entire_common_reserve": True,
        "star_reserve_dimension": star_reserve.shape[1],
        "source_contains_entire_star_reserve": True,
        "reserved_cell_zero_based": [b, c],
        "core_checks": core,
        "actual_mixed_correction_nonzero_entries": meta["nonzero_core_tail_corrections"],
        "radial_ranks": sorted(set(meta["radial_ranks"])),
        "all_radial_relation_checks": all(meta["relation_checks"]),
        "homogeneous_rank": homogeneous_rank,
        "augmented_rank": augmented_rank,
        "actual_residual_rank": augmented_rank - homogeneous_rank,
        "independent_reduced_augmented_rank": reduced_rank,
        "augmented_square_determinant_mod_prime": determinant,
        "expected_response_rank": expected_response,
        "status": "PASS" if expected_response == gamma else "EXPECTED_METHOD_FAILURE",
        "factor_recipe": recipe,
    }


def generic_tuple(a, gamma, split_padding=False):
    eps = (3 * a + gamma) % 8
    assert eps in (0, 4)
    u = (3 * (a - eps) + gamma) // 8
    reserve_dim = a - u - eps // 2
    rng = np.random.default_rng(2026120800 + a)
    if not split_padding:
        r = a - reserve_dim
        M = rng.integers(0, 100, (r, reserve_dim), dtype=np.int64)
        R = np.column_stack((np.eye(r, dtype=np.int64), M))
        X = np.repeat(R[:u], 2, axis=0)
        tags = [0, 1] * u
        if eps:
            X = np.vstack((X, R[u] + R[u + 1], R[u], R[u + 1]))
            tags += [0, 1, 1]
        W = np.vstack((-M, np.eye(reserve_dim, dtype=np.int64)))
    else:
        assert eps == 4
        n = a - 4
        M = rng.integers(0, 100, (u, n - u), dtype=np.int64)
        R = np.column_stack((np.eye(u, dtype=np.int64), M))
        X = np.zeros((2 * u + 3, a), dtype=np.int64)
        X[:2 * u, :n] = np.repeat(R, 2, axis=0)
        X[-3, n:] = 1
        X[-2, n:n + 2] = 1
        X[-1, n + 2:] = 1
        tags = [0, 1] * u + [0, 1, 1]
        W = np.zeros((a, reserve_dim), dtype=np.int64)
        W[:n, :n - u] = np.vstack((-M, np.eye(n - u, dtype=np.int64)))
        W[n:n + 2, -2] = [1, -1]
        W[n + 2:, -1] = [1, -1]
    # This identity holds over Z, not merely modulo the test prime.
    assert not np.any(X @ W)
    tau = gamma - reserve_dim
    assert 0 < tau <= u
    if eps:
        beta = np.zeros(a, dtype=np.int64)
        if split_padding:
            beta[n] = 1
            beta[n + 2] = -1
        else:
            beta[u] = 1
            beta[u + 1] = -1
        # This vector lies in W0=ann(H_star), but outside W=ann(H_E).
        assert not np.any(X[np.asarray(tags) == 0] @ beta)
        assert np.any(X @ beta)
        U = np.column_stack((W, beta, np.eye(a, dtype=np.int64)[:, :tau - 1])) % P
    else:
        U = np.column_stack((W, np.eye(a, dtype=np.int64)[:, :tau])) % P
    return X, tags, U


def chain_block(b):
    assert b >= 9 and b % 2 == 1
    u = (b - 1) // 2
    R = np.zeros((u, b), dtype=np.int64)
    for j in range(u):
        R[j, 2 * j:2 * j + 3] = 1
    return np.repeat(R, 2, axis=0), [0, 1] * u


def coupled_ten_block():
    H0 = np.zeros((4, 10), dtype=np.int64)
    H0[0, 0:3] = 1
    H0[1, 2:5] = 1
    H0[2, 5:8] = 1
    H0[3, 7:10] = 1
    v = np.zeros(10, dtype=np.int64)
    v[[0, 5]] = 1
    w = H0[3]
    # The star row is exactly the sum of the two E rows.
    return (np.vstack((np.repeat(H0[:3], 2, axis=0), 2 * w, w + v, w - v)),
            [0, 1] * 3 + [0, 1, 1])


def block_tuple(sizes):
    blocks = [coupled_ten_block() if b == 10 else chain_block(b) for b in sizes]
    a = sum(sizes)
    X = np.zeros((sum(len(t) for _, t in blocks), a), dtype=np.int64)
    tags, outside_vectors = [], []
    row_offset = col_offset = 0
    for b, (local_X, local_tags) in zip(sizes, blocks):
        X[row_offset:row_offset + len(local_tags), col_offset:col_offset + b] = local_X
        tags += local_tags
        if b in (10, 11):
            beta = np.zeros(a, dtype=np.int64)
            beta[col_offset] = 1
            if b == 10:
                # In W0=ker(H0) but not in ker(H1): the source contains
                # the entire six-dimensional star reserve of this block.
                beta[col_offset + 1] = -1
            outside_vectors.append(beta)
        row_offset += len(local_tags)
        col_offset += b
    W = rational_kernel(X)
    U = np.column_stack((W, *outside_vectors)) % P
    gamma = 4 * len(tags) - 3 * a
    assert U.shape[1] == gamma
    return a, gamma, X, tags, U


def main():
    records = []
    for a, gamma in [(11, 7), (21, 13), (25, 17), (31, 19),
                     (37, 21), (41, 25), (45, 29), (59, 35),
                     (63, 39), (97, 57), (101, 61)]:
        X, tags, U = generic_tuple(a, gamma)
        record = check_literal(
            "generic_coupled_first_stripe", a, gamma, X, tags, U,
            np.arange(1, a + 1, dtype=np.int64), gamma,
            recipe={"canonical_rows": "[I|M]", "M_integer_range": [0, 99],
                    "numpy_rng_seed": 2026120800 + a,
                    "first_reserve": "[-M;I]",
                    "outside_covectors": "epsilon 0: first gamma-delta coordinates; epsilon 4: e_u-e_(u+1) in W0/W, then first gamma-delta-1 coordinates",
                    "nodes": "integers 1,...,a"})
        records.append(record)
        print(json.dumps({k: record[k] for k in
                          ("name", "a", "gamma", "epsilon", "actual_residual_rank", "status")}), flush=True)
    for sizes in ([11], [9, 9, 11], [9, 11, 11],
                  [10, 9], [10, 11], [10, 9, 9, 9],
                  [10, 9, 9, 11], [10, 9, 11, 11], [10, 11, 11, 11]):
        a, gamma, X, tags, U = block_tuple(sizes)
        record = check_literal(
            "explicit_chain_and_coupled_ten_blocks", a, gamma, X, tags, U,
            np.asarray([pow(2, j + 1, P) for j in range(a)], dtype=np.int64), gamma,
            recipe={"block_sizes": sizes, "nodes": "integer powers 2^1,...,2^a",
                    "first_reserve": "exact rational nullspace of the displayed block rows",
                    "outside_covectors": "10-block: e1-e2 in W0/W; 11-block: e1"})
        records.append(record)
        print(json.dumps({k: record[k] for k in
                          ("name", "a", "gamma", "epsilon", "actual_residual_rank", "status")}), flush=True)
    a, gamma = 21, 13
    X, tags, U = generic_tuple(a, gamma, split_padding=True)
    records.append(check_literal(
        "split_perfect_four_padding_obstruction", a, gamma, X, tags, U,
        np.arange(1, a + 1, dtype=np.int64), gamma - 3,
        recipe={"padding": "independent perfect 4-block", "reason":
                "its three star-reserve directions have zero residual; the classified first stripe contains W0"}))
    a, gamma = 31, 19
    X, tags, U = generic_tuple(a, gamma)
    records.append(check_literal(
        "vanishing_low_degree_long_cell", a, gamma, X, tags, U,
        np.arange(1, a + 1, dtype=np.int64), 0, b=0, c=0,
        recipe={"long_tails": "T^L and T^3", "reason":
                "the exact no-overflow scalar coefficient is floor(3/2)-1=0"}))
    report = {
        "status": "PASS", "prime": P,
        "positive_literal_witness_count": sum(r["status"] == "PASS" for r in records),
        "expected_method_failure_count": sum(r["status"] != "PASS" for r in records),
        "records": records,
        "utility_source": str(SOURCE.relative_to(HERE.parents[4])),
        "utility_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": "Finite original-equation witnesses and two expected method failures. No uniform all-plane theorem is inferred from sample ranks.",
        "characteristic_zero_lift": (
            "Generic first rows and reserve bases are integral with XW=0 over Z. "
            "Explicit block reserves are computed over Q and then reduced at nonzero denominators. "
            "Outside covectors are actual coordinate vectors, so XU has the recorded positive rank. "
            "Long nodes and tails have integer lifts. Every recorded nonzero square modular determinant "
            "therefore gives a nonzero characteristic-zero minor of the same actual-factor recipe."
        ),
    }
    (HERE / "FIRST_STRIPE_CHECKS.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"],
                      "positive_literal_witness_count": report["positive_literal_witness_count"],
                      "expected_method_failure_count": report["expected_method_failure_count"]}), flush=True)


if __name__ == "__main__":
    main()
