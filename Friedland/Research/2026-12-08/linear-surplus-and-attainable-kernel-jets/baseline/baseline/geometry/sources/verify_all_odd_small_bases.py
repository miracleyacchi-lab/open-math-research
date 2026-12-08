"""Literal overflow coefficients and exact minor certificates for odd 9<=a<=31.

The infinite-dimensional statement is proved by projective incidence, not
extrapolated.  This script handles the finite sizes excluded by that bound.
It covers a superset of all positive overflow coefficients in Ferrers ideals.
"""
import hashlib
import json
import random
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
PRIME = 1000003


def full_column_minor(matrix, p):
    mat = np.array(matrix, dtype=np.int64, copy=True)
    labels = list(range(mat.shape[0]))
    pivot_labels = []
    for col in range(mat.shape[1]):
        possible = np.flatnonzero(mat[col:, col] % p)
        if not len(possible):
            return None, 0
        pivot = col + int(possible[0])
        mat[[col, pivot]] = mat[[pivot, col]]
        labels[col], labels[pivot] = labels[pivot], labels[col]
        pivot_labels.append(labels[col])
        inv = pow(int(mat[col, col]), -1, p)
        factors = mat[col + 1:, col] * inv % p
        mat[col + 1:, col:] = (
            mat[col + 1:, col:] - factors[:, None] * mat[col, col:][None, :]
        ) % p
    square = np.array([matrix[i] for i in pivot_labels], dtype=np.int64)
    value = 1
    for col in range(square.shape[0]):
        possible = np.flatnonzero(square[col:, col] % p)
        if not len(possible):
            raise AssertionError("selected rows lost rank")
        pivot = col + int(possible[0])
        if pivot != col:
            square[[col, pivot]] = square[[pivot, col]]
            value = -value
        value = value * int(square[col, col]) % p
        inv = pow(int(square[col, col]), -1, p)
        factors = square[col + 1:, col] * inv % p
        square[col + 1:, col:] = (
            square[col + 1:, col:] - factors[:, None] * square[col, col:][None, :]
        ) % p
    return pivot_labels, int(value)


def symmetric(nodes, p):
    e = [1] + [0] * len(nodes)
    for t in nodes:
        for j in range(len(nodes), 0, -1):
            e[j] = (e[j] + t * e[j - 1]) % p
    return e


def overflow_vectors(a, nodes, c, cprime, two_indices, p):
    s = (a - 1) // 2
    e = symmetric(nodes, p)
    columns = [[pow(t, n, p) for t in nodes] for n in range(s, a - 4)]
    previous, last = [], []
    for t in nodes:
        aa = (e[a - 1] + (-1) ** (s - 1) * sum(
            e[j] * pow(t, a - 1 - j, p)
            for j in range(s) if j % 2 == (s - 1) % 2
        )) % p
        bb = (-e[a] + (-1) ** s * sum(
            e[j] * pow(t, a - j, p)
            for j in range(s + 1) if j % 2 == s % 2
        )) % p
        inverse_cube = pow(pow(t, 3, p), -1, p)
        previous.append((c * pow(t, a - 4, p) - aa * inverse_cube) % p)
        if two_indices:
            # This is the origin cell on alpha_1=t^(s-2), not another overflow.
            last.append(pow(t, a - 3, p))
        else:
            last.append((cprime * pow(t, a - 3, p)
                         - (bb + (e[1] + t) * aa) * inverse_cube) % p)
    columns += [previous, last]
    assert len(columns) == s - 1
    return columns


def marked_rows(nodes, k, e, two_indices, p, rng):
    a = len(nodes)
    rows = []
    for _ in range(k):
        count = a - (2 if two_indices else 1)
        known = [rng.randrange(p) for _ in range(count)]
        c0 = -sum(known) % p
        if not two_indices:
            rows.append(known + [c0])
            continue
        c1 = -sum(x * pow(t, e, p) for x, t in zip(known, nodes)) % p
        v, w = pow(nodes[-2], e, p), pow(nodes[-1], e, p)
        penultimate = (c1 - w * c0) * pow(v - w, -1, p) % p
        rows.append(known + [penultimate, (c0 - penultimate) % p])
    for row in rows:
        assert sum(row) % p == 0
        if two_indices:
            assert sum(x * pow(t, e, p) for x, t in zip(row, nodes)) % p == 0
    return rows


def augmented(rows, nodes, columns, p):
    out = []
    for block, power in enumerate((3, 4, 0, 2)):
        for row in rows:
            left = [x * pow(t, power, p) % p for x, t in zip(row, nodes)]
            right = [0 if block < 2 else sum(
                x * pow(t, power, p) * f for x, t, f in zip(row, nodes, column)
            ) % p for column in columns]
            out.append(left + right)
    return out


def main():
    records = []
    retries = []
    for a in range(9, 33, 2):
        s = (a - 1) // 2
        j, rho = s % 4, s - 1
        k = (3 * s + j) // 4
        nodes = list(range(1, a + 1))
        assert len({t * t % PRIME for t in nodes}) == a
        cap = (s + 1) // 2
        for two_indices in (False, True):
            for c in range(1, cap + 1):
                for cprime in ([1] if two_indices else range(1, cap + 1)):
                    columns = overflow_vectors(a, nodes, c, cprime, two_indices, PRIME)
                    seed = 202612080000 + a * 1000 + int(two_indices) * 100 + c * 10 + cprime
                    rng = random.Random(seed)
                    for attempt in range(1, 31):
                        rows = marked_rows(nodes, k, s - 2, two_indices, PRIME, rng)
                        matrix = augmented(rows, nodes, columns, PRIME)
                        pivots, det = full_column_minor(matrix, PRIME)
                        if pivots is not None:
                            break
                        retries.append({"a": a, "two_indices": two_indices,
                                        "c": c, "cprime": cprime, "attempt": attempt})
                    else:
                        raise AssertionError((a, two_indices, c, cprime, "failed"))
                    raw = json.dumps({"X": rows, "matrix": matrix}, separators=(",", ":")).encode()
                    records.append({
                        "a": a, "s": s, "rho": rho, "gamma": 4 * k - a, "k": k,
                        "two_indices": two_indices, "c": c, "cprime": cprime,
                        "seed": seed, "attempt": attempt, "rows": len(matrix),
                        "columns": a + rho, "minor_rows": pivots,
                        "minor_determinant_mod_p": det,
                        "factor_and_matrix_sha256": hashlib.sha256(raw).hexdigest(),
                    })
        print(json.dumps({"a": a, "records_so_far": len(records)}), flush=True)
    result = {"status": "PASS", "prime": PRIME, "nodes": "1,...,a",
              "records": records, "failed_specializations": retries,
              "lift": "Keep random entries as integers, solve the final annihilator coordinates rationally, and use the same integer nodes and exact overflow formulas."}
    (HERE / "ALL_ODD_SMALL_BASE_CERTIFICATES.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "configurations": len(records), "retries": len(retries)}))


if __name__ == "__main__":
    main()
