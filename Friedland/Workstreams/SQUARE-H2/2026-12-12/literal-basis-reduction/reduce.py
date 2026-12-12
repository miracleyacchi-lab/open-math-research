"""Exact local basis reduction of retained EvenSeededLiteral plans (GF(1009)).
No matrix data is committed; --output writes only a local candidate certificate.
NumPy 2.3.5 PCG64 follows EvenSeededLiteral.factors. The original
fraction-free selector is replayed before projecting its columns.
"""
import argparse
import json
import re
from pathlib import Path
import numpy as np

P = 1009


def parse(path):
    s = Path(path).read_text()
    nums = [int(re.search(rf'\b{x} := (\d+)', s)[1]) for x in ('a', 'm', 'r')]
    arrays = [json.loads(re.search(rf'\b{x} := ([^\n}}]+)', s)[1].replace('#', '').strip())
              for x in ('ks', 'outgoing')]
    a, m, r = nums
    ks, out = arrays
    assert a == 2 * len(ks) and len(ks) == len(out) and sum(ks) == r
    assert r == (a*m*m+a+2*m-3)//(a+2*m-2) and not out[-1]
    return a, m, r, ks, out


def select(A, codes):
    """Same first-nonzero fraction-free row selection as TransposeMinor1009."""
    M = A.copy() % P
    order = list(codes)
    n = M.shape[1]
    for k in range(n):
        nz = np.flatnonzero(M[k:, k])
        if not len(nz):
            raise ValueError(f'zero pivot {k}/{n}')
        i = k + int(nz[0])
        M[[k, i]] = M[[i, k]]
        order[k], order[i] = order[i], order[k]
        ii = np.flatnonzero(M[k+1:, k]) + k+1
        M[ii, k:] = (M[k, k]*M[ii, k:] - M[ii, k:k+1]*M[k, k:]) % P
    return order[:n]


def inverse(A):
    n = len(A)
    M = np.concatenate((A.copy() % P, np.eye(n, dtype=np.int64)), axis=1)
    det = 1
    for k in range(n):
        nz = np.flatnonzero(M[k:, k])
        if not len(nz):
            raise ValueError('singular basis/minor')
        i = k + int(nz[0])
        if i != k:
            M[[k, i]] = M[[i, k]]
            det = -det
        p = int(M[k, k]); det = det*p % P
        M[k] = M[k]*pow(p, -1, P) % P
        f = M[:, k].copy(); f[k] = 0
        M = (M - f[:, None]*M[k]) % P
    V = M[:, n:]
    assert np.array_equal(A @ V % P, np.eye(n, dtype=np.int64))
    return V, det % P


def extend(Y):
    """Complete independent ordered own rows by standard coordinate rows."""
    m = Y.shape[1]
    basis, pivots, echelon = [], [], []
    for v in np.concatenate((Y, np.eye(m, dtype=np.int64))):
        u = v.copy() % P
        for p, e in zip(pivots, echelon):
            u = (u - u[p]*e) % P
        nz = np.flatnonzero(u)
        if len(nz):
            p = int(nz[0]); pivots.append(p)
            echelon.append(u*pow(int(u[p]), -1, P) % P); basis.append(v)
        elif len(basis) < len(Y):
            raise ValueError('own rows dependent')
        if len(basis) == m:
            break
    B = np.array(basis)
    assert np.array_equal(B[:len(Y)], Y)
    return inverse(B)[0]


def run(plan, b, output):
    a, m, r, ks, out = plan
    starts = np.cumsum([0, *ks]).tolist()
    rng = np.random.default_rng(2026120911+a*100003+m)
    Y = rng.integers(1, 997, (r, m), dtype=np.int64)
    Z = rng.integers(1, 997, (r, m), dtype=np.int64)
    owner, group, scale = [], [], []
    data = []
    for i, k in enumerate(ks):
        incoming = out[i-1] if i else []
        og = incoming + [1]*(k-sum(incoming))
        ts = rng.choice(np.arange(1, 997), len(og), replace=False)
        w = rng.integers(1, 997, 2*len(out[i]), dtype=np.int64)
        rx = np.zeros((r, 2), dtype=np.int64); sx = rx.copy()
        for g, t in zip(og, ts):
            j = len(owner); rx[j] = [1, t]
            owner += [i]*g; group += [j]*g; scale += list(range(g))
        j = starts[i+1]
        for l, g in enumerate(out[i]):
            sx[j] = w[2*l:2*l+2]; j += g
        data.append((rx, sx))
    assert len(owner) == r
    rx, sx = data[b]
    own = list(range(starts[b], starts[b+1])); k = len(own)
    x = np.array([rx[group[t]] if owner[t] == b else scale[t]*sx[group[t]]
                  if owner[t] == b+1 else [0, 0] for t in range(r)])
    slopes = x[own, 1]; assert np.all(x[own, 0] == 1)
    w = 2+2*m
    codes = [t*w+u for t in range(r) for u in range(2)]
    codes += [t*w+u for t in own for j in range(m) for u in (2+j, 2+m+j)]
    j = starts[b+1]
    for g in out[b]:
        codes += [r*w+(j+u)*r+j+v for u in range(g) for v in range(g) if u != v]
        j += g

    def col(c, Y, Z):
        if c >= r*w:
            t, u = divmod(c-r*w, r)
            assert owner[t] == owner[u] == b+1 and group[t] == group[u]
            return (x[t]-x[u])[:, None, None]*Y[u][None, :, None]*Z[t][None, None, :]
        t, u = divmod(c, w)
        M = np.zeros((2, m, m), dtype=np.int64)
        if u < 2:
            M[u] = np.outer(Y[t], Z[t])
        elif u < 2+m:
            M[:, u-2, :] = x[t, :, None]*Z[t]
        else:
            M[:, :, u-2-m] = x[t, :, None]*Y[t]
        return M

    full = select(np.array([col(c, Y, Z).ravel() for c in codes]), codes)
    SY, SZ = extend(Y[own]), extend(Z[own])
    YY, ZZ = Y @ SY % P, Z @ SZ % P
    eye = np.eye(m, dtype=np.int64)[:k]
    assert np.array_equal(YY[own], eye) and np.array_equal(ZZ[own], eye)
    coords = [(a, j, l) for j in range(m) for l in range(m) for a in range(2)
              if (not(j < k and l < k) or (j != l and slopes[j] == slopes[l]))
              and (not(j < k or l < k) or a == 1)]
    candidates = [c for c in full if c >= r*w or c % w < 2]

    def reduced(c):
        A = col(c, YY, ZZ)
        return [int(A[a, j, l] - (slopes[j if j < k else l]*A[0, j, l]
                   if j < k or l < k else 0)) % P for a, j, l in coords]

    rows = np.array([reduced(c) for c in candidates])
    selected = select(rows, candidates)
    M = np.array([reduced(c) for c in selected])
    _, det = inverse(M)
    # The retained row order must also pass the exact identity-pivot checker.
    T = M.copy() % P
    for i in range(len(T)):
        pivot = int(T[i, i]); assert pivot != 0
        T[i+1:, i:] = (pivot*T[i+1:, i:] - T[i+1:, i:i+1]*T[i, i:]) % P
    assert set(selected) <= set(full) and len(set(coords)) == len(coords)
    print(json.dumps(dict(block=b, full_dimension=2*m*m, reduced_dimension=len(coords),
                          original_selected=len(full), retained_nonlong=len(candidates),
                          reduced_det_mod_1009=det, normalized=True)))
    if output:
        payload = dict(layout=dict(owners=owner, groups=group, scales=scale),
                       data=dict(rx=rx.ravel().tolist(), sx=sx.ravel().tolist(),
                                 yy=YY.ravel().tolist(), zz=ZZ.ravel().tolist(),
                                 columns=selected, pivots=list(range(len(coords)))),
                       own=own, coords=[a*m*m+j*m+l for a,j,l in coords])
        Path(output).write_text(json.dumps(payload, separators=(',', ':'))+'\n')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', help='retained EvenLiteralSeeded...Input.lean')
    ap.add_argument('--block', type=int, required=True)
    ap.add_argument('--output', help='local transient JSON (do not commit)')
    args = ap.parse_args()
    plan = parse(args.input)
    assert 0 <= args.block < len(plan[3])
    run(plan, args.block, args.output)
