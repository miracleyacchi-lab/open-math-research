"""Exact finite-field experiments on actual nu3 radial/mixed equations.

This is a finite witness/control script, not an all-plane detector theorem.
The equations are reconstructed literally from the pinned raw model.  No
frozen source directory is imported or modified.
"""
from pathlib import Path
import json
import numpy as np

P = 1000003
HERE = Path(__file__).resolve().parent


def rref(mat, columns=None):
    a = np.asarray(mat, dtype=np.int64).copy() % P
    if columns is None:
        columns = a.shape[1]
    piv, row = [], 0
    for col in range(columns):
        nz = np.flatnonzero(a[row:, col])
        if not len(nz):
            continue
        pivot = row + int(nz[0])
        a[[row, pivot]] = a[[pivot, row]]
        a[row] = a[row] * pow(int(a[row, col]), -1, P) % P
        coeff = a[:, col].copy()
        coeff[row] = 0
        a = (a - coeff[:, None] * a[row][None, :]) % P
        piv.append(col)
        row += 1
        if row == len(a):
            break
    return a, piv


def rank(mat):
    return len(rref(mat)[1])


def kernel(mat):
    rr, piv = rref(mat)
    free = [i for i in range(mat.shape[1]) if i not in piv]
    out = np.zeros((mat.shape[1], len(free)), dtype=np.int64)
    out[free, np.arange(len(free))] = 1
    out[piv] = -rr[:len(piv), free] % P
    assert not np.any(mat @ out % P)
    return out


def literal(a, X, ym, zm, nonzero=True, forcing=None, nodes=None):
    s, h = (a - 1) // 2, (a + 1) // 2
    rho = s - 1
    t = (np.arange(1, a + 1, dtype=np.int64) if nodes is None
         else np.asarray(nodes, dtype=np.int64))
    yp = list(range(s + 1, 2 * s)) + [3, 2]
    zp = list(range(3, s + 2)) + [1, s + 2]
    Y = np.array([[pow(int(v), e, P) for e in yp] for v in t])
    Z = np.array([[pow(int(v), e, P) for e in zp] for v in t])
    if not nonzero:
        Y[:, -1] = 0
        Z[:, -1] = 0
    k = X.shape[0]
    if forcing is None:
        forcing = []
    # A forcing is (alpha vector, B-coordinate, C-coordinate).
    H = np.zeros((4 * k, 3 * a), dtype=np.int64)
    B = np.zeros((4 * k, len(forcing)), dtype=np.int64)
    radial_ranks, relation_checks = [], []
    correction_nonzero = 0
    for i in range(a):
        rows, rhs = [], []
        for j in range(a):
            if i == j:
                continue
            dy, dz = (Y[j] - Y[i]) % P, (Z[j] - Z[i]) % P
            dt, ds = int(t[j] - t[i]) % P, int(t[j]**2 - t[i]**2) % P
            rows.append(list(dt * dz % P) + list(ds * dy % P) + [dt * ds % P])
            rhs.append([(-int(alpha[i]) * int(dy[b]) * int(dz[c])) % P
                        for alpha, b, c in forcing])
        raw = np.asarray(rows, dtype=np.int64)
        rr, piv = rref(np.column_stack((raw, np.asarray(rhs).reshape(a - 1, len(forcing)))), 2 * h + 1)
        radial_ranks.append(len(piv))
        assert len(piv) == a - 1
        free = [col for col in range(2 * h + 1) if col not in piv]
        ker = np.zeros((2 * h + 1, 3), dtype=np.int64)
        ker[free, np.arange(3)] = 1
        ker[piv] = -rr[:len(piv), free] % P
        particular = np.zeros((2 * h + 1, len(forcing)), dtype=np.int64)
        particular[piv] = rr[:len(piv), 2 * h + 1:]
        relation = np.zeros(2 * h + 1, dtype=np.int64)
        relation[rho] = 1
        relation[h + rho] = -pow(int(t[i]), 3, P) % P
        if nonzero:
            relation[rho + 1] = pow(int(t[i]), s + 1, P)
            relation[h + rho + 1] = -pow(int(t[i]), 2, P) % P
        relation_checks.append(not np.any(relation @ ker % P))
        mix = np.zeros((4 * k, 2 * h + 1), dtype=np.int64)
        corr = np.zeros((4 * k, len(forcing)), dtype=np.int64)
        for mu in range(k):
            x = int(X[mu, i])
            mix[4 * mu, :h] = x * zm[mu] % P
            mix[4 * mu + 1, :h] = x * int(t[i]) * zm[mu] % P
            mix[4 * mu + 2, h:2*h] = x * ym[mu] % P
            mix[4 * mu + 3, h:2*h] = x * int(t[i])**2 * ym[mu] % P
            for col, (alpha, b, c) in enumerate(forcing):
                corr[4 * mu + 1, col] = (x * int(alpha[i]) * int(Y[i, b]) * int(zm[mu, c])) % P
                corr[4 * mu + 3, col] = (x * int(alpha[i]) * int(ym[mu, b]) * int(Z[i, c])) % P
        correction_nonzero += int(np.count_nonzero(corr))
        H[:, 3*i:3*i+3] = mix @ ker % P
        B = (B + mix @ particular + corr) % P
    return H, B, {'radial_ranks': radial_ranks, 'relation_checks': relation_checks,
                  'nonzero_core_tail_corrections': correction_nonzero,
                  'Y_powers': yp, 'Z_powers': zp}


def paired(a, u, seed=20261208):
    s, h = (a - 1) // 2, (a + 1) // 2
    rng = np.random.default_rng(seed)
    X0 = rng.integers(0, P, (u, a), dtype=np.int64)
    assert rank(X0) == u
    X = np.repeat(X0, 2, axis=0)
    ym = np.zeros((2*u, h), dtype=np.int64)
    ym[0::2, s-1] = 1
    ym[1::2, s] = 1
    zm = ym.copy()
    A = kernel(X0)
    gamma = 8 * u - 3 * a
    forcing = [(A[:, j], 0, 1) for j in range(min(gamma, A.shape[1]))]
    H, B, metadata = literal(a, X, ym, zm, True, forcing)
    H0, B0, _ = literal(a, X, ym, zm, False, forcing)
    result = {'a': a, 'u': u, 'k': 2*u, 'gamma': gamma,
              'first_span': rank(X), 'reserve_dimension': A.shape[1],
              'homogeneous_rank': rank(H), 'target_homogeneous_rank': 3*a,
              'augmented_rank': rank(np.column_stack((H, B))),
              'zero_tail_homogeneous_rank': rank(H0),
              'forcing_columns': len(forcing), **metadata}
    data = {'X0': X0.tolist(), 'alpha': A.tolist(), 'ym': ym.tolist(), 'zm': zm.tolist()}
    return result, data


def main():
    cases = [(9,4), (11,5), (13,6), (17,7), (19,8), (25,11), (33,14), (41,18)]
    records = []
    for a, u in cases:
        result, data = paired(a, u)
        records.append(result)
        print(json.dumps(result), flush=True)
        if a == 9:
            (HERE / 'PAIR_GADGET_A9_FACTORS.json').write_text(json.dumps(data, indent=2) + '\n')
    (HERE / 'PAIR_GADGET_EXPERIMENT.json').write_text(json.dumps({'prime': P, 'records': records}, indent=2) + '\n')


if __name__ == '__main__':
    main()
