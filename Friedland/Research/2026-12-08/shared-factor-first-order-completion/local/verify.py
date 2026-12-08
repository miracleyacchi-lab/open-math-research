"""Exact controls of the low-own half-arm theorem, using actual labels.

The symbolic proof is in PROOF.md. No matrix dumps, floating point ranks,
rank-dependent retries, or prime-dependent factor choices are used.
"""
import hashlib
import json
from pathlib import Path
from random import Random

import numpy as np

HERE = Path(__file__).resolve().parent
PRIMES = (1009, 1013)


def rank(matrix, prime):
    a = np.array(matrix, dtype=np.int64) % prime
    # The second prime uses reversed row and column orders.
    if prime == PRIMES[1]:
        a = a[::-1, ::-1].copy()
    r = 0
    for j in range(a.shape[1]):
        hits = np.flatnonzero(a[r:, j])
        if not hits.size:
            continue
        h = r + int(hits[0])
        a[[r, h]] = a[[h, r]]
        a[r, j:] = a[r, j:] * pow(int(a[r, j]), -1, prime) % prime
        a[r + 1:, j:] = (a[r + 1:, j:]
                         - a[r + 1:, j, None] * a[r, j:]) % prime
        r += 1
        if r == a.shape[0]:
            break
    return r


def columns(b, c, points):
    out = np.zeros((2 * b * c, len(points) * (2 + b + c)), dtype=np.int64)
    col = 0
    for x, y, z in points:
        for h in range(2):
            for j in range(b):
                for k in range(c):
                    out[(h * b + j) * c + k, col] = y[j] * z[k]
            col += 1
        for h in range(b):
            for i in range(2):
                for k in range(c):
                    out[(i * b + h) * c + k, col] = x[i] * z[k]
            col += 1
        for h in range(c):
            for i in range(2):
                for j in range(b):
                    out[(i * b + j) * c + h, col] = x[i] * y[j]
            col += 1
    return out


def e(n, i):
    return [int(j == i) for j in range(n)]


def addvec(n, *indices):
    return [indices.count(i) for i in range(n)]


def digest(points):
    raw = json.dumps(points, separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def initial_columns(b, c, t, external):
    width = 2 + b + c
    own = list(range(t * width))
    radial = [i * width + h for i in range(t, t + external) for h in range(2)]
    shared_b = list(range(t * width + 2, t * width + 2 + b))
    shared_c = list(range(t * width + 2 + b, (t + 1) * width))
    return own + radial, shared_b, shared_c


def prescribed_probes(b, c, t):
    """The ordered actual rank-one pairs in Sections 2--3, not generic rows."""
    probes = []
    free_rows = list(range(t + 1, b))
    unmarked_columns = list(range(t, c))

    def coord(i, j):
        probes.append((e(b, i), e(c, j)))

    def rowpair(i, j, k):
        probes.append((addvec(b, i, j), e(c, k)))

    def colpair(i, j, k):
        probes.append((e(b, i), addvec(c, j, k)))

    def cross(i, j, k, ell):
        probes.append((addvec(b, i, j), addvec(c, k, ell)))

    for i in free_rows:
        for j in unmarked_columns:
            coord(i, j)
    row_left = []
    if (t + 1) % 2 == 0:
        for j in unmarked_columns:
            rows = list(range(t)) if j == t else list(range(t + 1))
            if len(rows) % 2:
                row_left.append((rows.pop(0), j))
            for h in range(0, len(rows), 2):
                rowpair(rows[h], rows[h + 1], j)
    else:
        for j in unmarked_columns:
            rows = list(range(t)) if j == t else list(range(t + 1))
            if j != t:
                leave = (j - t - 1) % 2
                rows.remove(leave)
                row_left.append((leave, j))
            for h in range(0, len(rows), 2):
                rowpair(rows[h], rows[h + 1], j)
        while len(row_left) >= 2:
            (i, k), (j, ell) = row_left[:2]
            del row_left[:2]
            cross(i, j, k, ell)
    col_left = []
    for h, i in enumerate(free_rows):
        cols = list(range(t))
        if t % 2:
            leave = 1 - h % 2
            cols.remove(leave)
            col_left.append((i, leave))
        for j in range(0, len(cols), 2):
            colpair(i, cols[j], cols[j + 1])
    while len(col_left) >= 2:
        (i, k), (j, ell) = col_left[:2]
        del col_left[:2]
        cross(i, j, k, ell)
    if row_left and col_left:
        i, k = row_left[0]
        j, ell = col_left[0]
        assert i != ell  # distinct own covector directions
        cross(i, j, k, ell)
    elif row_left or col_left:
        coord(*(row_left + col_left)[0])
    n = 2 * b * c - t * (b + c) - c - 1
    assert len(probes) == (n + 1) // 2
    return probes


def main():
    failures, constructed, random_rows = [], [], []
    counts = {"constructed_prefixes": 0, "generic_systems": 0, "rank_computations": 0}
    shapes = [(3, 3, 2), (3, 4, 2), (4, 4, 2), (4, 5, 3),
              (5, 5, 3), (6, 7, 3), (6, 6, 4), (7, 8, 3), (7, 7, 6)]
    for b, c, t in shapes:
        probes = prescribed_probes(b, c, t)
        points = [([1, i + 1], e(b, i), e(c, i)) for i in range(t)]
        points += [([1, 0], e(b, t), e(c, t))]
        points += [([1, 0], y, z) for y, z in probes]
        matrix = columns(b, c, points)
        n = 2 * b * c - t * (b + c) - c - 1
        values = {}
        for prime in PRIMES:
            vals = []
            for h in range(len(probes) + 1):
                base, _, half = initial_columns(b, c, t, h + 1)
                actual = 2 * b * c - rank(matrix[:, base + half], prime)
                expected = max(0, n - 2 * h)
                vals.append(actual)
                counts["constructed_prefixes"] += 1
                counts["rank_computations"] += 1
                if actual != expected:
                    failures.append({"kind": "prescribed_prefix", "shape": [b, c, t],
                                     "prime": prime, "prefix": h,
                                     "actual": actual, "expected": expected})
            values[str(prime)] = vals
        constructed.append({"b": b, "c": c, "t": t, "initial_half_corank": n,
                            "probe_count": len(probes), "factors_sha256": digest(points),
                            "half_corank_by_prefix": values})

    # Independent fixed integer long factors, with deliberately distinct first
    # directions. Counts include both half-arm transitions and tiny residuals.
    for b, c, t in shapes:
        d0 = 2 * b * c - t * (b + c)
        chalf = (d0 - (c - 1) + 1) // 2
        ext = sorted({1, max(1, chalf - 1), max(1, chalf),
                      max(1, d0 // 2 - 1), max(1, d0 // 2), d0 // 2 + 1})
        rng = Random(817233 + b * 10000 + c * 100 + t)
        def vec(n):
            return [rng.randrange(-41, 42) for _ in range(n)]
        points = [([1, i + 1], vec(b), vec(c)) for i in range(t)]
        points += [([1, 0], vec(b), vec(c)) for _ in range(max(ext))]
        matrix = columns(b, c, points)
        record = {"b": b, "c": c, "t": t, "E": ext,
                  "factors_sha256": digest(points), "coranks": {}}
        for prime in PRIMES:
            vals = []
            for external in ext:
                base, b_arm, c_arm = initial_columns(b, c, t, external)
                expected = tuple(max(0, d0 - 2 * external - k)
                                 for k in (0, b - 1, c - 1, b + c - 2))
                actual = tuple(2 * b * c - rank(matrix[:, base + extra], prime)
                               for extra in ([], b_arm, c_arm, b_arm + c_arm))
                vals.append(actual)
                counts["generic_systems"] += 1
                counts["rank_computations"] += 4
                if actual != expected:
                    failures.append({"kind": "fixed_integer_control", "shape": [b, c, t],
                                     "E": external, "prime": prime,
                                     "actual": actual, "expected": expected})
            record["coranks"][str(prime)] = vals
        random_rows.append(record)
    report = {"status": "FAIL" if failures else "PASS", "primes": PRIMES,
              "same_integer_factors_at_both_primes": True, "rank_dependent_retries": 0,
              "proof_sha256": hashlib.sha256((HERE / "PROOF.md").read_bytes()).hexdigest(),
              "code_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              **counts, "failures": failures, "constructed": constructed,
              "fixed_integer_controls": random_rows,
              "scope": "finite transcription controls; uniform proof is symbolic",
              "global_direct_sum_proved": False, "full_conjecture_proved": False}
    (HERE / "VERIFICATION.json").write_text(json.dumps(report, separators=(",", ":")) + "\n")
    print(json.dumps({k: report[k] for k in ("status", *counts, "rank_dependent_retries", "failures")}))
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
