"""Actual rank-one projected-normal derivative: reciprocal-hyperplane witness.

No random sampling is used. Rebuild all actual equations and compare their
normalized derivative with an independently specified block diagonal matrix.
"""
from itertools import product
from pathlib import Path
import json
import numpy as np
import sympy as sp


def rref(matrix, prime):
    a = np.array(matrix, dtype=np.int64, copy=True) % prime
    row = 0
    pivots = []
    for col in range(a.shape[1]):
        nz = np.flatnonzero(a[row:, col])
        if len(nz) == 0:
            continue
        other = row + int(nz[0])
        a[[row, other]] = a[[other, row]]
        a[row] = a[row] * pow(int(a[row, col]), -1, prime) % prime
        ids = np.arange(len(a)) != row
        a[ids] = (a[ids] - a[ids, col, None] * a[row]) % prime
        pivots.append(col)
        row += 1
        if row == len(a):
            break
    return a, pivots


def rank(matrix, prime):
    return len(rref(matrix, prime)[1])


def inverse(matrix, prime):
    size = len(matrix)
    reduced, pivots = rref(
        np.column_stack((matrix, np.eye(size, dtype=np.int64))), prime
    )
    assert pivots == list(range(size))
    return reduced[:, size:]


def verify_one(q, p, w, k, prime):
    assert q >= w >= 2 and p >= 1 and k >= 1
    assert prime > w + 1
    d, h = q + p, min(p, k)
    basis_a = np.eye(d, dtype=np.int64)
    basis_w = np.eye(w, dtype=np.int64)
    root = np.ones(w, dtype=np.int64)
    ell = np.ones((q, w), dtype=np.int64)
    ell[w - 1, w - 1] = 2
    wanted = np.zeros((q, w), dtype=np.int64)
    for a in range(w - 1):
        wanted[a, a] = 1
        wanted[a, w - 1] = -1
    wanted[w - 1, 0] = 1
    wanted[w - 1, w - 1] = -2
    wanted %= prime
    assert rank(wanted[:w], prime) == w

    m = np.zeros((q, p, w), dtype=np.int64)
    for a, j in product(range(w), range(h)):
        tau = int(wanted[a].sum()) * pow(int(ell[a].sum()), -1, prime) % prime
        m[a, j] = (tau * ell[a] - wanted[a]) * pow(w, -1, prime) % prime
        assert int(m[a, j].sum()) % prime == 0
        inv_ell = np.array([pow(int(z), -1, prime) for z in ell[a]])
        actual_row = (ell[a] * int(m[a, j] @ inv_ell) - w * m[a, j]) % prime
        assert np.array_equal(actual_row, wanted[a])

    normals = np.zeros((q, d, w), dtype=np.int64)
    for a in range(q):
        normals[a, a] = ell[a]
        normals[a, q:] = -m[a]
    normals %= prime
    n = np.array([
        [(basis_w[s + 1] - ell[a, s + 1] * basis_w[0]) % prime
         for s in range(w - 1)]
        for a in range(q)
    ])
    x, v, lifts = [], [], []
    for a, s in product(range(q), range(w - 1)):
        x.append(basis_a[a])
        v.append(n[a, s])
        lifts.append(np.zeros(k, dtype=np.int64))
    for j, i in product(range(p), range(w)):
        vec = basis_a[q + j].copy()
        for a in range(q):
            vec[a] = m[a, j, i] * pow(int(ell[a, i]), -1, prime) % prime
        x.append(vec)
        v.append(basis_w[i])
        lift = np.zeros(k, dtype=np.int64)
        if j < h:
            lift[j] = 1
        lifts.append(lift)
    x, v, lifts = map(lambda a: np.array(a, dtype=np.int64) % prime, (x, v, lifts))
    t = d * w - q
    products = (x[:, :, None] * v[:, None, :]).reshape(t, d * w) % prime
    assert rank(products, prime) == t
    assert not np.any(products @ normals.reshape(q, -1).T % prime)
    evaluation = np.einsum("adw,w->ad", normals, root) % prime
    assert rank(evaluation, prime) == q
    assert not np.any(evaluation[:, q:])

    # Solve every actual differentiated annihilator equation, normalized at
    # the q e_alpha evaluations, with no use of the closed-form answer.
    normalization = np.array([np.outer(basis_a[a], root).ravel() for a in range(q)])
    square = np.vstack((products, normalization))
    square_inverse = inverse(square, prime)
    contractions = np.einsum("adw,td->taw", normals, x) % prime
    rhs = (contractions[:, :, :, None] * lifts[:, None, None, :]).reshape(t, q * w * k) % prime
    derivatives = (square_inverse @ np.vstack((rhs, np.zeros((q, q * w * k), dtype=np.int64))) % prime)
    derivatives = derivatives.reshape(d, w, q, w, k)
    raw = np.einsum("v,pvail->apil", root, derivatives[q:]) % prime

    predicted = np.zeros((q, p, w, k), dtype=np.int64)
    for a, j in product(range(w), range(h)):
        predicted[a, j, :, j] = wanted[a]
    assert np.array_equal(raw, predicted), (q, p, w, k, prime, "entrywise")
    actual_rank = rank(raw.reshape(q * p, w * k), prime)
    assert actual_rank == w * h
    if q == w or k <= p:
        assert actual_rank == min(k * w, q * p)
    return {"q": q, "p": p, "w": w, "k": k, "prime": prime,
            "literal_product_rank": t, "differential_rank": actual_rank,
            "source_dimension": k * w, "target_dimension": q * p}


def rational_width_check(w):
    rows = []
    for a in range(w):
        ell = sp.ones(1, w)
        row = sp.zeros(1, w)
        if a < w - 1:
            row[a], row[w - 1] = 1, -1
        else:
            ell[w - 1] = 2
            row[0], row[w - 1] = 1, -2
        assert sum(row[i] / ell[i] for i in range(w)) == 0
        tau = sum(row) / sum(ell)
        m = (tau * ell - row) / w
        assert sum(m) == 0
        recovered = ell * sum(m[i] / ell[i] for i in range(w)) - w * m
        assert recovered == row
        rows.append(row)
    determinant = sp.Matrix.vstack(*rows).det()
    assert determinant == -1
    return {"width": w, "selected_row_determinant": str(determinant)}


if __name__ == "__main__":
    checks = []
    cases = set()
    for w in (2, 3, 4, 5):
        for q in (w, w + 1, w + 3):
            for p in (1, 2, w, w + 2):
                for k in (1, p, p + 2):
                    cases.add((q, p, w, k))
    for prime in (1009, 1013):
        for q, p, w, k in sorted(cases):
            checks.append(verify_one(q, p, w, k, prime))
        print(f"prime {prime}: {len(cases)} literal systems passed", flush=True)
    rational = [rational_width_check(w) for w in range(2, 15)]
    result = {"status": "PASS", "literal_derivative_systems": len(checks),
              "rational_width_checks": rational, "checks": checks,
              "scope": "Controls of explicit all-parameter proof; not a proof of full Friedland conjecture."}
    Path(__file__).with_name("verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: {len(checks)} raw systems, {len(rational)} exact rational controls", flush=True)
