#!/usr/bin/env python3
"""Exact controls for PROOF.md; no finite-to-infinite inference."""
from __future__ import annotations

from collections import deque
from hashlib import sha256
import json
from pathlib import Path
import time

import numpy as np


class Dinic:
    def __init__(self, n: int):
        self.g = [[] for _ in range(n)]

    def add(self, u: int, v: int, cap: int):
        i, j = len(self.g[u]), len(self.g[v])
        self.g[u].append([v, j, cap, cap])
        self.g[v].append([u, i, 0, 0])
        return u, i

    def flow(self, s: int, t: int):
        total = 0
        while True:
            lev = [-1] * len(self.g)
            lev[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for v, _, c, _ in self.g[u]:
                    if c and lev[v] < 0:
                        lev[v] = lev[u] + 1
                        q.append(v)
            if lev[t] < 0:
                return total
            pos = [0] * len(self.g)

            def dfs(u, f):
                if u == t:
                    return f
                while pos[u] < len(self.g[u]):
                    e = self.g[u][pos[u]]
                    v, rev, cap, _ = e
                    if cap and lev[v] == lev[u] + 1:
                        sent = dfs(v, min(f, cap))
                        if sent:
                            e[2] -= sent
                            self.g[v][rev][2] += sent
                            return sent
                    pos[u] += 1
                return 0

            while True:
                f = dfs(s, 10**30)
                if not f:
                    break
                total += f


def parameters(a, m):
    den = a + 2 * m - 2
    r = (a * m * m + den - 1) // den
    return r, m * m - r, 2 * m - 2


def allocation(a, m):
    r, h, ell = parameters(a, m)
    c = m - 1
    source = r + a
    sink = source + 1
    net = Dinic(sink + 1)
    for i in range(r):
        net.add(source, i, 2 * c)
    edges = [[net.add(i, r + j, c) for j in range(a)] for i in range(r)]
    for j in range(a):
        net.add(r + j, sink, h)
    assert net.flow(source, sink) == a * h
    d = [[net.g[u][k][3] - net.g[u][k][2] for u, k in row] for row in edges]
    assert all(sum(row) <= ell for row in d)
    for j in range(a):
        col = [row[j] for row in d]
        assert sum(col) == h
        assert max(col, default=0) <= c
        top = sorted(col, reverse=True)
        # Since capacity depends only on subset cardinality, the largest
        # k entries certify EVERY subset of that cardinality exactly.
        prefix = 0
        for k, val in enumerate(top, 1):
            prefix += val
            cap = min(h, k * (2 * m - k - 1)) if k <= m else h
            assert prefix <= cap
    return d


def rref(mat, p):
    mat = np.array(mat, dtype=np.int64, copy=True) % p
    row = 0
    pivots = []
    for col in range(mat.shape[1]):
        inds = np.flatnonzero(mat[row:, col])
        if not len(inds):
            continue
        pivot = row + int(inds[0])
        mat[[row, pivot]] = mat[[pivot, row]]
        mat[row] = mat[row] * pow(int(mat[row, col]), -1, p) % p
        active = np.flatnonzero(mat[:, col])
        active = active[active != row]
        mat[active] = (mat[active] - mat[active, col, None] * mat[row]) % p
        pivots.append(col)
        row += 1
        if row == mat.shape[0]:
            break
    return mat, pivots


def rank(mat, p):
    return len(rref(mat, p)[1])


def actual_control(a, m, p, seed):
    r, h, ell = parameters(a, m)
    rng = np.random.default_rng(seed)
    # Fixed small integer representatives: same Y,Z,X at both primes.
    y = rng.integers(1, 100, (r, m), dtype=np.int64)
    z = rng.integers(1, 100, (r, m), dtype=np.int64)
    x = rng.integers(1, 100, (r, a), dtype=np.int64)
    x[:, 0] = 1
    rad = np.array([np.outer(y[i], z[i]).ravel() for i in range(r)]) % p
    red, piv = rref(rad, p)
    assert len(piv) == r
    free = [j for j in range(m * m) if j not in set(piv)]
    quotient = np.zeros((m * m, h), dtype=np.int64)
    quotient[free] = np.eye(h, dtype=np.int64)
    for j, pivot in enumerate(piv):
        quotient[pivot] = -red[j, free] % p
    assert not np.any(rad @ quotient % p)

    counts = [sum(row) for row in allocation(a, m)]
    selected = []
    for i in range(r):
        e = np.eye(m, dtype=np.int64)
        arms = np.array([np.outer(e[j], z[i]).ravel() for j in range(m)] +
                        [np.outer(y[i], e[j]).ravel() for j in range(m)])
        ri, pi = rref(arms @ quotient % p, p)
        assert len(pi) == ell
        selected.append(ri[:counts[i]])
    n = a * h
    assert sum(counts) == n
    # Columns are the actual selected quotient tangent vectors.
    tangent = np.column_stack([np.kron(x[i], u) for i, ui in enumerate(selected) for u in ui]) % p
    assert tangent.shape == (n, n)
    # The canonical quiver differential has central F variables and
    # leaf maps into ker(x_i), represented by e_j-x_ij*e_0.
    diff = np.zeros((a * n, a * n), dtype=np.int64)
    offset = 0
    leaf_offset = n
    for i, ui in enumerate(selected):
        for k, u in enumerate(ui):
            for j in range(a):
                diff[a * offset + j, j * h:(j + 1) * h] = u
            for j in range(1, a):
                diff[a * offset, leaf_offset] = x[i, j]
                diff[a * offset + j, leaf_offset] = -1
                leaf_offset += 1
            offset += 1
    assert offset == n and leaf_offset == a * n
    rt, rd = rank(tangent, p), rank(diff, p)
    assert rd == (a - 1) * n + rt
    assert a * n - rd == n - rt
    return {"a": a, "m": m, "r": r, "prime": p,
            "selected_dimensions": counts, "tangent_size": n,
            "tangent_rank": rt, "hom_ext_matrix_size": a * n,
            "hom_ext_matrix_rank": rd, "common_nullity": n - rt,
            "integer_factors_sha256": sha256(y.tobytes()+z.tobytes()+x.tobytes()).hexdigest()}


def main():
    start = time.monotonic()
    arithmetic = 0
    for a in range(3, 151):
        for m in range(a, 301):
            r, h, ell = parameters(a, m)
            assert r >= m and r * ell >= a * h
            assert h <= r * (m - 1)
            assert h >= ell
            # All min-cut inequalities are checked, no floating point.
            assert all(t * h <= r * min(t * (m - 1), ell) for t in range(1, a + 1))
            arithmetic += 1
    flows = 0
    for a in range(3, 13):
        for m in range(a, 25):
            allocation(a, m)
            flows += 1
    exceptional = []
    for p in range(1, 501):
        m = 2 * p + 1
        r, h, ell = parameters(3, m)
        assert (r, h, ell) == (3 * p + 1, 4 * p * p + p, 4 * p)
        assert r * ell - 3 * h == p
        exceptional.append({"p": p, "m": m, "count_rank": r, "known_generic_rank": r + 1})
    actual = [actual_control(a, m, p, 128310 + 100 * a + m)
              for a, m in [(3, 3), (3, 4), (4, 4), (5, 5)]
              for p in [1009, 1013]]
    out = {"status": "passed", "arithmetic_formats": arithmetic,
           "integer_flow_formats": flows,
           "each_flow_checks_all_subset_capacities_by_sorted_prefix": True,
           "exceptional_family_arithmetic_cases": len(exceptional),
           "exceptional_examples": exceptional[:5],
           "actual_factor_hom_kernel_controls": actual,
           "proof_scope": "Uniform flow and Hom-kernel identities proved on paper; no new generic-rank coverage, no geometric Lean verification.",
           "elapsed_seconds": round(time.monotonic()-start, 3)}
    here = Path(__file__).resolve().parent
    (here / "verification.json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
