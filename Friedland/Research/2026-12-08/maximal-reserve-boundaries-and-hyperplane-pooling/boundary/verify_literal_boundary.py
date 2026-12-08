"""Independent original radial solves and actual mixed-head ranks.

The closed A/B overflow formula is used only for comparison, not to build
the radial solutions or the actual mixed response matrix.
"""
import json
import random
from pathlib import Path

import numpy as np

from verify_all_odd_small_bases import (
    PRIME, full_column_minor, marked_rows, overflow_vectors,
)

HERE = Path(__file__).resolve().parent


def solve_square(coefficients, rhs, p):
    a = np.concatenate((np.array(coefficients, dtype=np.int64),
                        np.array(rhs, dtype=np.int64)), axis=1)
    n = len(coefficients)
    for col in range(n):
        nonzero = np.flatnonzero(a[col:, col] % p)
        assert len(nonzero), ("singular literal radial system", col)
        pivot = col + int(nonzero[0])
        a[[col, pivot]] = a[[pivot, col]]
        a[col] = a[col] * pow(int(a[col, col]), -1, p) % p
        factors = a[:, col].copy()
        factors[col] = 0
        a = (a - factors[:, None] * a[col][None, :]) % p
    assert np.array_equal(a[:, :n], np.eye(n, dtype=np.int64))
    return a[:, n:].tolist()


def div_difference(tj, ti, power, p):
    return (pow(tj, power, p) - pow(ti, power, p)) * pow(tj - ti, -1, p) % p


def literal_strips(nodes, s, p):
    # pstar is the free coordinate; all other strip/corner coefficients
    # are solved from original radial equations.  Each reserved tensor is
    # Y_power tensor Z_4.  Include a final homogeneous RHS pstar=ti^3.
    ypowers = list(range(s + 1, 2 * s))
    zpowers = list(range(3, s + 2))
    by_slice = []
    for i, ti in enumerate(nodes):
        matrix, rhs = [], []
        for jj, tj in enumerate(nodes):
            if jj == i:
                continue
            zdiv = [div_difference(tj, ti, d, p) for d in zpowers]
            ydiv = [div_difference(tj, ti, d, p) for d in ypowers]
            qstar = (tj + ti) * div_difference(tj, ti, 3, p) % p
            matrix.append(zdiv + [(tj + ti) * y % p for y in ydiv]
                          + [(tj + ti) % p, qstar])
            z4 = div_difference(tj, ti, 4, p)
            rhs.append([(-y * z4) % p for y in ydiv] + [-pow(ti, 3, p) % p])
        solved = solve_square(matrix, rhs, p)
        # Rows: p reserved, q reserved, corner, qstar.  Last RHS homogeneous.
        homogeneous = [row[-1] for row in solved]
        assert homogeneous[-1] == 1
        assert homogeneous[-2] == 0
        assert all(x == 0 for x in homogeneous[len(zpowers):len(zpowers) + len(ypowers)])
        expected_p = [(-ti if d == 3 else -1 if d == 4 else 0) % p for d in zpowers]
        assert homogeneous[:len(zpowers)] == expected_p
        by_slice.append({"qstar": solved[-1][:-1], "homogeneous": homogeneous})
    return by_slice


def actual_mixed_matrix(X, nodes, strips, s, two_indices, p):
    rho = s - 1
    out = []
    # Literal core marks are y=star and z=star.  A reserved beta/chi gives
    # F_i(Y_i,z)=beta(Y_i)*chi(star)=0 and F_i(y,Z_i)=beta(star)*chi(Z_i)=0.
    # Include those actual terms explicitly in the row construction.
    beta_at_mixed_star = 0
    chi_at_mixed_star = 0
    for block in range(4):
        for x in X:
            homogeneous = []
            for ti, xi in zip(nodes, x):
                pstar = pow(ti, 3, p)
                qstar = 1
                value = (pstar, ti * pstar, qstar, ti * ti * qstar)[block]
                homogeneous.append(xi * value % p)
            extra = []
            for col in range(rho):
                total = 0
                for i, (ti, xi) in enumerate(zip(nodes, x)):
                    if two_indices and col == rho - 1:
                        y_power = s + 1
                        alpha = pow(ti, s - 2, p)
                        qstar = strips[i]["qstar"][0] * alpha % p
                    else:
                        y_power = s + 1 + col
                        alpha = 1
                        qstar = strips[i]["qstar"][col]
                    pstar = 0
                    core_tail_b = alpha * pow(ti, y_power, p) * chi_at_mixed_star
                    core_tail_c = alpha * beta_at_mixed_star * pow(ti, 4, p)
                    value = (pstar, ti * pstar + core_tail_b,
                             qstar, ti * ti * qstar + core_tail_c)[block]
                    total += xi * value
                extra.append(total % p)
            out.append(homogeneous + extra)
    return out


def main():
    records = []
    for a in (9, 11, 13, 15, 33, 35):
        s = (a - 1) // 2
        rho, j = s - 1, s % 4
        k = (3 * s + j) // 4
        nodes = list(range(1, a + 1))
        strips = literal_strips(nodes, s, PRIME)
        direct_columns = [[strip["qstar"][c] for strip in strips] for c in range(rho)]
        expected = overflow_vectors(a, nodes, 1, 1, False, PRIME)
        assert direct_columns == expected, (a, "literal overflow disagrees")
        for two_indices in (False, True):
            seed = 2026120810000 + 10 * a + int(two_indices)
            rng = random.Random(seed)
            for attempt in range(1, 11):
                X = marked_rows(nodes, k, s - 2, two_indices, PRIME, rng)
                actual = actual_mixed_matrix(X, nodes, strips, s, two_indices, PRIME)
                pivots, det = full_column_minor(actual, PRIME)
                if pivots is not None:
                    break
            else:
                raise AssertionError((a, two_indices, "literal rank failed"))
            hom_pivots, hom_det = full_column_minor([row[:a] for row in actual], PRIME)
            assert hom_pivots is not None
            records.append({"a": a, "s": s, "rho": rho, "gamma": 4*k-a, "k": k,
                            "two_indices": two_indices, "seed": seed, "attempt": attempt,
                            "homogeneous_rank": a, "augmented_rank": a+rho,
                            "response_rank_mod_homogeneous": rho,
                            "minor_rows": pivots, "minor_determinant_mod_p": det,
                            "homogeneous_minor_determinant_mod_p": hom_det,
                            "original_radial_solves": a, "literal_rhs_per_solve": rho+1,
                            "both_actual_core_tail_terms_evaluated": True})
    result = {"status": "PASS", "prime": PRIME, "records": records,
              "scope": "Original radial solves followed by literal four mixed head equations; no predicted Schur entries used to form the ranks."}
    (HERE / "LITERAL_BOUNDARY_CHECKS.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": "PASS", "systems": len(records),
                      "dimensions": sorted({r["a"] for r in records}),
                      "all_homogeneous_ranks_equal_a": all(r["homogeneous_rank"] == r["a"] for r in records),
                      "all_response_ranks_equal_rho": all(r["response_rank_mod_homogeneous"] == r["rho"] for r in records),
                      "retries": sum(r["attempt"] - 1 for r in records)}, indent=2))


if __name__ == "__main__":
    main()
