"""Small exact controls with an independently assembled column matrix.

No floating point ranks, downloads, retries, or writes are used. All factors
are deterministic. Finite tests check transcription, not the universal proof.
"""
import json
from random import Random

import numpy as np


def rank(a, prime):
    # Reverse both coordinate orders and use right-to-left column pivots.
    a = np.array(a[::-1, ::-1], dtype=np.int64) % prime
    r = 0
    for c in range(a.shape[1] - 1, -1, -1):
        hits = np.flatnonzero(a[r:, c])
        if not hits.size:
            continue
        pivot = r + int(hits[-1])
        a[[r, pivot]] = a[[pivot, r]]
        a[r, : c + 1] = a[r, : c + 1] * pow(int(a[r, c]), -1, prime) % prime
        a[r + 1 :, : c + 1] = (
            a[r + 1 :, : c + 1]
            - a[r + 1 :, c, None] * a[r, : c + 1]
        ) % prime
        r += 1
        if r == a.shape[0]:
            break
    return r


def two_arm_columns(n, p, q, rows, radials):
    a = np.zeros((n * p * q, len(rows) * q + len(radials) * n), dtype=np.int64)
    col = 0
    for x, y in rows:
        for z in range(q):
            for i in range(n):
                for j in range(p):
                    a[(i * p + j) * q + z, col] = x[i] * y[j]
            col += 1
    for y, z in radials:
        for i in range(n):
            for j in range(p):
                for h in range(q):
                    a[(i * p + j) * q + h, col] = y[j] * z[h]
            col += 1
    return a


def random_two_arm(n, p, q, k, s):
    rng = Random(0)
    def vector(d):
        return [rng.randrange(1, 97) for _ in range(d)]
    rows = [(vector(n), vector(p)) for _ in range(k)]
    radials = [(vector(p), vector(q)) for _ in range(s)]
    return two_arm_columns(n, p, q, rows, radials)


def kernel_rows(a, prime):
    a = np.array(a, dtype=np.int64) % prime
    pivots = []
    for c in range(a.shape[1]):
        r = len(pivots)
        hits = np.flatnonzero(a[r:, c])
        if not hits.size:
            continue
        h = r + int(hits[0])
        a[[r, h]] = a[[h, r]]
        a[r] = a[r] * pow(int(a[r, c]), -1, prime) % prime
        for i in range(a.shape[0]):
            if i != r:
                a[i] = (a[i] - a[i, c] * a[r]) % prime
        pivots.append(c)
        if len(pivots) == a.shape[0]:
            break
    out = []
    for free in range(a.shape[1]):
        if free in pivots:
            continue
        v = np.zeros(a.shape[1], dtype=np.int64)
        v[free] = 1
        for r, c in enumerate(pivots):
            v[c] = -a[r, free] % prime
        out.append(v)
    return out


def fourier_control(prime):
    n, u, p, q, s = 5, 3, 3, 5, 9
    assert (prime - 1) % p == 0
    omega = next(
        w for h in range(2, prime)
        if (w := pow(h, (prime - 1) // p, prime)) != 1
    )
    rows = []
    for j in range(p):
        w = [[pow(e + 1, h, prime) * pow(omega, e * j, prime) % prime
              for h in range(u)] for e in range(n)]
        y = np.eye(p, dtype=np.int64)[j]
        for x in kernel_rows(np.array(w).T, prime):
            rows.append((x, y))
    rng = Random(0)
    radials = []
    for mode in range(p):
        y = [pow(omega, mode * j, prime) for j in range(p)]
        for _ in range(3):
            radials.append((y, [rng.randrange(1, 97) for _ in range(q)]))
    actual = rank(two_arm_columns(n, p, q, rows, radials), prime)
    assert actual <= 72
    return {"prime": prime, "rank": actual, "proved_upper": 72, "ambient": 75}


def tangent_columns(a, b, c, points):
    matrix = np.zeros((a * b * c, len(points) * (a + b + c)), dtype=np.int64)
    col = 0
    for x, y, z in points:
        for h in range(a):
            for j in range(b):
                for k in range(c):
                    matrix[(h * b + j) * c + k, col] = y[j] * z[k]
            col += 1
        for h in range(b):
            for i in range(a):
                for k in range(c):
                    matrix[(i * b + h) * c + k, col] = x[i] * z[k]
            col += 1
        for h in range(c):
            for i in range(a):
                for j in range(b):
                    matrix[(i * b + j) * c + h, col] = x[i] * y[j]
            col += 1
    return matrix


def main():
    primes = [1009, 1013]
    controls = []
    for n, u, p, q, s, target in [
        (29, 9, 4, 5, 7, 580),
        (29, 9, 3, 2, 1, 147),
        (29, 20, 3, 2, 5, 172),
        (5, 3, 3, 5, 9, 75),
    ]:
        k = (n - u) * p
        matrix = random_two_arm(n, p, q, k, s)
        ranks = [rank(matrix, prime) for prime in primes]
        assert ranks == [target, target], (n, u, p, q, s, ranks)
        controls.append(dict(n=n, u=u, p=p, q=q, s=s, rank=ranks,
                             unrestricted_formula=k*q+min(u*p*q,n*s)))
    rng = Random(0)
    points = [tuple([rng.randrange(1, 97) for _ in range(d)] for d in (3, 4, 4))
              for _ in range(6)]
    known_exception = []
    for r, target in [(5, 44), (6, 48)]:
        ranks = [rank(tangent_columns(3, 4, 4, points[:r]), prime) for prime in primes]
        assert ranks == [target, target], (r, ranks)
        known_exception.append({"format": [3, 4, 4], "r": r, "ranks": ranks,
                                "upper_bound_source": "AOP Proposition 4.10 for r=5; ambient for r=6"})
    result = dict(primes=primes, two_arm_controls=controls,
                  fourier_controls=[fourier_control(p) for p in (1009, 1021)],
                  known_subgeneric_exception=known_exception,
                  interpretation="Finite exact controls; universal claims depend on the written proofs.")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
