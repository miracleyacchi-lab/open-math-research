"""Exact checks of the proved conic interpolation formula; no extrapolation."""

import json
from pathlib import Path

import numpy as np


def rank_mod(matrix, prime):
    a = np.array(matrix, dtype=np.int64, copy=True) % prime
    row = 0
    for col in range(a.shape[1]):
        nz = np.flatnonzero(a[row:, col])
        if not len(nz):
            continue
        pivot = row + int(nz[0])
        a[[row, pivot]] = a[[pivot, row]]
        a[row, col:] = a[row, col:] * pow(int(a[row, col]), -1, prime) % prime
        if row + 1 < a.shape[0]:
            coefficients = a[row + 1:, col].copy()
            a[row + 1:, col:] = (
                a[row + 1:, col:] - coefficients[:, None] * a[row, col:]
            ) % prime
        row += 1
        if row == a.shape[0]:
            break
    return row


def full_jacobian(x, y, z, prime):
    a, r = x.shape
    b, _ = y.shape
    c, _ = z.shape
    out = np.zeros((a * b * c, r * (a + b + c)), dtype=np.int64)
    column = 0
    for i in range(r):
        for axis, size in enumerate((a, b, c)):
            for j in range(size):
                factors = [x[:, i], y[:, i], z[:, i]]
                unit = np.zeros(size, dtype=np.int64)
                unit[j] = 1
                factors[axis] = unit
                value = np.einsum("a,b,c->abc", *factors).reshape(-1) % prime
                out[:, column] = value
                column += 1
    return out


def check(h, prime):
    r, m = 3 * h, 2 * h
    rng = np.random.default_rng(12345 + prime + 97 * h)
    t = np.arange(1, r + 1, dtype=np.int64)
    p = rng.integers(0, prime, size=(r, h), dtype=np.int64)
    q = rng.integers(0, prime, size=(r, h), dtype=np.int64)
    krylov_p = np.concatenate([p, t[:, None] * p, (t*t)[:, None] * p], axis=1)
    krylov_q = np.concatenate([q, t[:, None] * q, (t*t)[:, None] * q], axis=1)
    assert rank_mod(krylov_p, prime) == r
    assert rank_mod(krylov_q, prime) == r
    y = np.concatenate([p, t[:, None] * p], axis=1).T % prime
    z = np.concatenate([q, t[:, None] * q], axis=1).T % prime
    x = np.stack([np.ones(r, dtype=np.int64), t, t*t]) % prime
    evaluation = np.einsum("ri,rj->rij", p, q).reshape(r, h*h) % prime
    eval_rank = rank_mod(evaluation, prime)
    assert eval_rank == min(r, h*h)
    jacobian = full_jacobian(x, y, z, prime)
    observed = 3*m*m - rank_mod(jacobian, prime)
    predicted = max(0, h*h - 3*h)
    assert observed == predicted

    # Check the entire proposed h^2-dimensional augmented kernel, rather
    # than only one conormal. The full equations on it reduce to evaluation.
    conormal = np.zeros((3*m*m, h*h), dtype=np.int64)
    for i in range(h):
        for j in range(h):
            coefficient = np.zeros((3, m, m), dtype=np.int64)
            coefficient[0, h+i, h+j] = 1
            coefficient[1, i, h+j] = -1
            coefficient[1, h+i, j] = -1
            coefficient[2, i, j] = 1
            conormal[:, i*h+j] = coefficient.reshape(-1) % prime
    compressed = jacobian.T @ conormal % prime
    assert rank_mod(conormal, prime) == h*h
    assert rank_mod(compressed, prime) == eval_rank
    for label in range(r):
        block = compressed[label*(3+2*m):(label+1)*(3+2*m)]
        assert not np.any(block[3:])
        assert np.array_equal(block[0], t[label]**2 * evaluation[label] % prime)
        assert np.array_equal(block[1], -2*t[label] * evaluation[label] % prime)
        assert np.array_equal(block[2], evaluation[label])

    # A fixed unrestricted first-factor control distinguishes the conic
    # obstruction from generic defect in this known even-square family.
    unrestricted_x = rng.integers(0, prime, size=(3, r), dtype=np.int64)
    unrestricted_corank = 3*m*m - rank_mod(full_jacobian(unrestricted_x, y, z, prime), prime)
    assert unrestricted_corank == 0
    return {
        "h": h, "format": [3, m, m], "r": r, "prime": prime,
        "krylov_rank": r, "evaluation_rank": eval_rank,
        "conic_corank": observed, "predicted_corank": predicted,
        "unrestricted_first_factor_corank": unrestricted_corank,
        "rank_dependent_retries": 0,
    }


if __name__ == "__main__":
    results = [check(h, prime) for prime in (1009, 1013) for h in range(1, 7)]
    report = {
        "claim": "exact conic specialization corank max(0,h^2-3h)",
        "scope": "12 finite-field validation examples; general proof is in the companion note",
        "results": results,
        "status": "PASS",
    }
    target = Path(__file__).with_name("verify_conic.json")
    target.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": "PASS", "cases": len(results), "output": str(target)}))
