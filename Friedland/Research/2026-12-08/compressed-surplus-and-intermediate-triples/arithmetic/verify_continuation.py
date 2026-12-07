"""Exact targeted controls for compressed tails and actual graph-triple matrices.

The infinite results are the accompanying proofs. This script uses no producer
Schur matrices: its graph controls build every original tangent/first-arm column.
"""

import json
import random
from pathlib import Path


def cd(n, d):
    assert d > 0
    return -((-n) // d)


def R(a, m):
    return cd(a * m * m, a + 2 * m - 2)


def pars(a, nu, d):
    s = (a - 1) // 2
    h = s + (nu == 3)
    assert (nu * a + d) % 4 == 0
    k = (nu * a + d) // 4
    E = a + 2 * h - 2
    Z = a * h * h - k * E
    assert 4 * Z == a * (a - 2) ** 2 - d * E
    return h, k, E, Z


def available(a, nu, d):
    assert d > 0 and d % 2 and (nu * a + d) % 4 == 0
    if nu == 1:
        return a >= {1: 11, 3: 13, 5: 19, 7: 25}.get(d, 3 * d)
    return a >= {1: 9, 3: 15, 5: 21, 7: 27, 9: 33}.get(d, 3 * d + 2)


REPAIRS = {
    17: (3, 5, 975, [(2, 4), (3, 2)], 0),
    21: (1, 7, 1841, [(1, 7)], 14),
    23: (3, 7, 2513, [(2, 5), (3, 3)], 0),
    29: (3, 9, 5181, [(2, 6), (3, 4)], 24),
}


def pair_corank(b, t, E):
    if t == 1:
        return max(0, (b - 1) ** 2 - E) + max(0, b * b - 1 - E)
    assert 2 <= t <= b
    return max(0, 2 * b * b - 2 * b * t - 2 * E)


def tail_control(a):
    s = (a - 1) // 2
    d = 3 if a == 15 else 2 * ((a - 3) // 6) + 1
    nu = 1 if (a + d) % 4 == 0 else 3
    h, k, E, Z = pars(a, nu, d)
    bound = Z
    repair = None
    if a in REPAIRS:
        rn, rd, bound, distribution, c0 = REPAIRS[a]
        assert (rn, rd) == (nu, d)
        p, b0 = a - d, h - d
        assert sum(number for _, number in distribution) == p // 2
        assert sum(t * number for t, number in distribution) == k
        actual_c0 = sum(number * pair_corank(b0, t, k - t)
                        for t, number in distribution)
        assert actual_c0 == c0
        assert k <= b0 * b0 and k <= p * b0
        assert bound == a * h * h - p * b0 * b0 + c0 - 3 * d * k
        assert s >= d + 3
        assert a >= (3 * d if nu == 1 else 3 * d + 2)
        repair = {"p": p, "b0": b0, "central_corank_bound": c0,
                  "pair_distribution": distribution, "core_bound": bound}
    else:
        assert available(a, nu, d)
    assert bound >= Z
    q0 = cd(bound, d)
    L = h + 2 * q0
    assert q0 >= s * s
    assert a * q0 + k == R(a, L)
    assert L < 2 * a * a
    if a >= 17:
        assert 2 * L < 3 * a * a
    if a not in REPAIRS:
        C = a * (a - 2) ** 2
        pwidth = 0 if d % 4 == 3 else 1
        assert L == 2 * cd(C - d * (a - 2 + 2 * pwidth), 4 * d) + pwidth

    other_nu, other_d = 4 - nu, d - 2
    assert available(a, other_nu, other_d)
    oh, ok, oE, oZ = pars(a, other_nu, other_d)
    oq = cd(oZ, other_d)
    last = oq - (1 if nu == 1 else 2)
    assert q0 <= last
    checks = []
    for q in sorted({q0, q0 + 1, last - 1, last, last + 1}):
        if q < q0:
            continue
        m, r = h + 2 * q, a * q + k
        assert r == R(a, m)
        gap = r - s * (m - s // 2)
        assert gap > 0
        candidate = r + s + 1
        assert candidate == R(a, m + 1) + (q == last + 1)
        if nu == 1:
            assert (candidate == R(a, m + 1)) == (other_d * q < oZ)
        else:
            assert (candidate == R(a, m + 1)) == (other_d * (q + 1) < oZ)
        checks.append({"q": q, "budget_gap": gap,
                       "candidate_overcount": candidate - R(a, m + 1)})
    assert h + 2 * (last + 1) + 1 == oh + 2 * oq
    assert a * oq + ok == R(a, oh + 2 * oq)

    # Actual ceiling transitions, not just full span at a fixed excessive count.
    levels = sorted({(-nu * a) % 4, d, max((-nu * a) % 4, d - 4)})
    interval_checks = []
    for level in levels:
        ih, ik, iE, iZ = pars(a, nu, level)
        lo = cd(iZ, level)
        assert a * lo + ik == R(a, ih + 2 * lo)
        endpoint = None
        if level > 4:
            _, _, _, lowerZ = pars(a, nu, level - 4)
            endpoint = cd(lowerZ, level - 4) - 1
            assert a * endpoint + ik == R(a, ih + 2 * endpoint)
            assert a * (endpoint + 1) + ik == R(a, ih + 2 * (endpoint + 1)) + 1
            if level == d:
                assert q0 <= endpoint
        interval_checks.append({"surplus": level, "critical_first_q": lo,
                                "critical_last_q": endpoint})
    return {"a": a, "nu": nu, "surplus": d, "Z": Z,
            "core_bound": bound, "start_q": q0, "L": L,
            "initial_slack": d * q0 - Z,
            "source_denominator": 2 * L + a - 2,
            "last_bridge_q": last, "companion_nu": other_nu,
            "companion_q": oq, "checks": checks,
            "critical_intervals": interval_checks, "repair": repair}


def determinant3(M, p):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])) % p


def inverse3(M, p):
    W = [[v % p for v in row] + [int(i == j) for j in range(3)]
         for i, row in enumerate(M)]
    for j in range(3):
        pivot = next(i for i in range(j, 3) if W[i][j])
        W[j], W[pivot] = W[pivot], W[j]
        inv = pow(W[j][j], -1, p)
        W[j] = [x * inv % p for x in W[j]]
        for i in range(3):
            if i != j:
                f = W[i][j]
                W[i] = [(u - f * v) % p for u, v in zip(W[i], W[j])]
    return [row[3:] for row in W]


def product(A, B, p):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % p
             for j in range(3)] for i in range(3)]


def cross(x, y, p):
    return [(x[1] * y[2] - x[2] * y[1]) % p,
            (x[2] * y[0] - x[0] * y[2]) % p,
            (x[0] * y[1] - x[1] * y[0]) % p]


def good_bases(X, lambdas, p):
    if any(determinant3(M, p) == 0 for M in X):
        return False
    Tstar = []
    for M, lam in zip(X, lambdas):
        MD = [[M[i][j] * lam[j] % p for j in range(3)] for i in range(3)]
        Tstar.append(product(MD, inverse3(M, p), p))
    for j in range(len(X)):
        for g in range(len(X)):
            if j == g:
                continue
            lines = []
            for i in range(3):
                x = [X[g][z][i] % p for z in range(3)]
                tx = [sum(Tstar[j][z][v] * x[v] for v in range(3)) % p
                      for z in range(3)]
                lines.append(cross(x, tx, p))
            if determinant3([[lines[i][j] for i in range(3)] for j in range(3)], p) == 0:
                return False
    return True


def unit(d, i):
    return [int(i == j) for j in range(d)]


def tensor(x, y, z):
    return [u * v * w for u in x for v in y for w in z]


class ColumnRank:
    def __init__(self, N, p, reverse=False):
        self.N, self.p, self.reverse = N, p, reverse
        self.basis = {}

    def add(self, column):
        p, N = self.p, self.N
        v = [x % p for x in column]
        positions = range(N - 1, -1, -1) if self.reverse else range(N)
        for i in positions:
            if not v[i]:
                continue
            if i in self.basis:
                f = v[i]
                w = self.basis[i]
                for j in range(N):
                    v[j] = (v[j] - f * w[j]) % p
            else:
                inv = pow(v[i], -1, p)
                self.basis[i] = [x * inv % p for x in v]
                return

    def rank(self):
        return len(self.basis)


def graph_control(s, e, c):
    b, t = 2 * s + e, 3 * s
    assert c >= max(b, t)
    E0 = s * (c - 2 * s - 1) + e * (c - s)
    N, D = 3 * b * c, 3 * E0
    assert D == N - t * (b + c + 1)
    rng = random.Random(20261208 + 1000 * s + 100 * e + c)
    lambdas = [[1 + 3 * j, 2 + 3 * j, 3 + 3 * j] for j in range(s)]
    for trial in range(100):
        X = [[[rng.randrange(-3, 5) for _ in range(3)] for _ in range(3)]
             for _ in range(s)]
        if all(good_bases(X, lambdas, p) for p in [1009, 1013]):
            break
    else:
        raise AssertionError("No small common eigenbasis witness found")
    points = []
    for j in range(s):
        for i in range(3):
            x = [X[j][u][i] for u in range(3)]
            y = [0] * b
            y[2 * j], y[2 * j + 1] = -lambdas[j][i], 1
            points.append({"x": x, "y": y, "z": unit(c, 3 * j + i)})
    probes = []
    for j in range(s):
        for col in range(t, c):
            probes.append({"y": unit(b, 2 * j), "z": unit(c, col)})
        for g in range(s):
            if g != j:
                z = [int(3 * g <= col < 3 * g + 3) for col in range(c)]
                probes.append({"y": unit(b, 2 * j), "z": z})
    for l in range(e):
        for col in range(t, c):
            probes.append({"y": unit(b, 2 * s + l), "z": unit(c, col)})
        for g in range(s):
            for pair in [(0, 1), (1, 2)]:
                z = [int(col in [3 * g + q for q in pair]) for col in range(c)]
                probes.append({"y": unit(b, 2 * s + l), "z": z})
    assert len(probes) == E0
    probes.append(probes[0] if probes else {"y": unit(b, 0), "z": unit(c, 0)})
    traces = []
    for p in [1009, 1013]:
        ranker = ColumnRank(N, p, reverse=(p == 1013))
        for point in points:
            x, y, z = point["x"], point["y"], point["z"]
            for i in range(3):
                ranker.add(tensor(unit(3, i), y, z))
            for j in range(b):
                ranker.add(tensor(x, unit(b, j), z))
            for l in range(c):
                ranker.add(tensor(x, y, unit(c, l)))
        trace = [ranker.rank()]
        assert trace[0] == N - D
        for E, probe in enumerate(probes, 1):
            for i in range(3):
                ranker.add(tensor(unit(3, i), probe["y"], probe["z"]))
            trace.append(ranker.rank())
            assert N - trace[-1] == max(0, D - 3 * E)
        traces.append({"prime": p, "reverse_pivots": p == 1013,
                       "rank_trace": trace})
    return {"s": s, "e": e, "b": b, "c": c, "t": t,
            "E0": E0, "ambient": N, "own_corank": D,
            "basis_trial": trial, "X": X, "eigenvalues": lambdas,
            "own_points": points, "ordered_probes": probes, "traces": traces}


def family_control(s):
    assert s >= 3
    a, M = 2 * s + 1, s * (2 * s - 1)
    ks = [0, 2] if s % 2 else [1]
    divisibility = []
    for k in ks:
        m = M - k
        r = s * m
        assert m % 2 and m >= a + 1 and R(a, m) == r
        assert s * (a + 2 * m - 2) - a * m == k
        assert a >= 2 * s and m >= 3 * s
        E3 = r - 3 * s
        required = s * (m - 2 * s - 1) + (m - s)
        assert E3 >= required
        assert ((m - 3) // 2) * (2 * s) + 3 * s == r
        divisibility.append({"m": m, "r": r, "ceiling_integer": k,
                             "triple_E": E3, "triple_required_E": required})
    intervals = None
    if s % 2:
        r0 = s * M
        Jodd = (a * (a - 2) - 1) // (a - 6)
        Jeven = (a * (s - 1) + 1) // (a - 4)
        for j in [0, 1, Jodd, Jodd + 1]:
            m, r = M + 2 * j, r0 + a * j
            assert r * (a + 2 * m - 2) - a * m * m == j * (a - 2)
            assert (r == R(a, m)) == (j <= Jodd)
        for j in [0, 1, Jeven, Jeven + 1]:
            m, r = M + 2 * j, r0 + a * j
            assert r - s * (m - s // 2) == j + s * (s // 2)
            candidate = r + s + 1
            assert candidate * (a + 2 * (m + 1) - 2) - a * (m + 1) ** 2 == a * (s + j)
            assert (candidate == R(a, m + 1)) == (j <= Jeven)
        intervals = {"odd_last_j": Jodd, "even_last_j": Jeven}
    return {"a": a, "s": s, "divisibility": divisibility, "intervals": intervals}


def main():
    selected = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35,
                37, 41, 43, 47, 51, 101, 1001, 10001]
    tails = [tail_control(a) for a in selected]
    expected = {13: 258, 15: 416, 17: 399, 19: 541, 21: 536, 23: 730,
                25: 934, 27: 925, 29: 1167, 31: 1435, 33: 1426,
                35: 1716, 41: 2379, 51: 3577, 101: 14949}
    assert all(row["L"] == expected[row["a"]] for row in tails if row["a"] in expected)
    graphs = [graph_control(*config) for config in [(2, 0, 6), (2, 1, 6),
                                                    (3, 1, 9), (2, 2, 8)]]
    families = [family_control(s) for s in [3, 4, 5, 6, 7, 9, 15]]
    result = {"status": "ALL_EXACT_CONTINUATION_CONTROLS_PASSED",
              "scope": "Targeted integer gates and original tangent/first-arm matrices; no broad scan.",
              "tail_controls": tails, "graph_literal_controls": graphs,
              "divisibility_and_interval_controls": families}
    path = Path(__file__).with_name("CONTINUATION_CHECKS.json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(result["status"])
    print("tail dimensions:", len(tails))
    print("original graph configurations:", len(graphs), "at two primes each")
    print("original graph prefix ranks:", sum(len(t["rank_trace"]) for g in graphs for t in g["traces"]))
    print("uniform-family parameter controls:", len(families))
    print("basis trials:", [g["basis_trial"] for g in graphs])


if __name__ == "__main__":
    main()
