#!/usr/bin/env python3
"""Fourth gap: exact finite complement and independent validation of packet tables."""
from collections import Counter

def ceil(x, y):
    return (x + y - 1) // y

def early(a, b, t):
    L = a + b - 2
    c = L + t
    R = ceil(a * b * c, L + c)
    E = a * b - R
    if R % a == 0:
        return 'divisible'
    if R == ceil(a * (2 * b + t), 4) and b >= 3 * t + 8:
        return 'four'
    s = 1
    while s + 1 < a and (s + 1) * (L - s) <= E:
        s += 1
    if E <= s * L:
        return 'canonical'
    return ''

def graph(a, b, t):
    L = a + b - 2
    c = L + t
    R = ceil(a * b * c, L + c)
    M = [(i + 1) * R // a - i * R // a for i in range(a)]
    K = [b - m for m in M]
    d = [M[i] + M[(i + 1) % a] - b for i in range(a)]
    e = [c - M[g] - M[g - 1] for g in range(a)]
    X = [K[g] * e[g] - R + M[g] + M[g - 1] for g in range(a)]
    return (M, K, d, e, X)

def gen_graph(a, b, t, M):
    c = a + b - 2 + t
    R = sum(M)
    K = [b - m for m in M]
    d = [M[i] + M[(i + 1) % a] - b for i in range(a)]
    e = [c - M[g] - M[g - 1] for g in range(a)]
    X = [K[g] * e[g] - R + M[g] + M[g - 1] for g in range(a)]
    return (M, K, d, e, X)

def tilt(a, b, t, k):
    L = a + b - 2
    R = ceil(a * b * (L + t), 2 * L + t)
    m = b // 2
    if b % 2 == 0:
        l = a * (m + 1) - R
        if k + l < 0 or 4 * k + 2 * l > a:
            return
        M = [m, m + 1] * (k + l) + [m + 2, m + 1] * k + [m + 1] * (a - 4 * k - 2 * l)
    else:
        h = R - a * (m + 1)
        if min(h, a - h) < k:
            return
        M = [m + 1] * (a - h - k + 1) + [m + 2] * (h - k + 1) + [m + 1, m + 2] * (k - 1)
    assert sum(M) == R and len(M) == a
    return gen_graph(a, b, t, M)

def prop(a, b, t, D):
    if not D:
        return 'miss'
    M, K, d, e, X = D
    if min(X) < 0:
        return 'neg'
    if min(K) <= 0 or min(M) <= 0 or min(e) <= 0:
        return 'bad'
    J = sorted(set(d))
    if min(d) < 1 or len(J) < 2 or max(J) - min(J) != len(J) - 1:
        return 'bad'
    assert a >= 8 and sum(M) == ceil(a * b * (a + b - 2 + t), 2 * (a + b - 2) + t)
    T = sum((m * j for m, j in zip(M, d)))
    sig = T - sum(X)
    assert sig == (a + b - 2) * sum(M) - (a + b - 2 + t) * (a * b - sum(M)) and sig >= 0
    Z = [x + (i + 1) * sig // a - i * sig // a for i, x in enumerate(X)]
    w = Z[:]
    Q = {}
    for q, j in enumerate(J):
        S = [m for m, u in zip(M, d) if u == j]
        n = len(S)
        p = j + 1
        cost = 2 * j + 1
        if n < 4:
            return 'few'
        if min(e) < 2 * j + 1:
            return 'pp'
        if min(S) < cost * (ceil(a, n) + 1):
            return 'sm'
        if q < len(J) - 2:
            N = sum(S)
            v = [z * N // T for z in Z]
            idx = sorted(range(a), key=lambda i: Z[i] * N % T, reverse=True)
            for i in idx[:N - sum(v)]:
                v[i] += 1
        elif q == len(J) - 2:
            N = sum((m for m, u in zip(M, d) if u == j + 1))
            y = [z * N // T - (z * N // T - x) % j for z, x in zip(Z, w)]
            idx = sorted(range(a), key=lambda i: Z[i] * N - y[i] * T, reverse=True)
            assert (N - sum(y)) % j == 0
            for i in idx[:(N - sum(y)) // j]:
                y[i] += j
            v = [(x - (j + 1) * s) // j for x, s in zip(w, y)]
        else:
            v = y
        Q[j] = v
        w = [x - j * u for x, u in zip(w, v)]
        assert sum(S) == sum(v)
        if min(v) < 2 * cost:
            return 'sm'
        if sum(S) - cost * (a + n - 1) < max(max(S) + 2 * max(v), 2 * max(S) + max(v)):
            return 'hall'
    assert all((x == 0 for x in w))
    if not all((sum(((j + 1) * ceil(Q[j][i], e[i]) for j in J)) <= K[i] for i in range(a))):
        return 'load'
    return 'transport'

def packet_slots(a, M, K, e, d, edges):
    loads = [[0] * e[i] for i in range(a)]
    for h, k, p, w in sorted(edges, key=lambda edge: d[edge[0]] + edge[3], reverse=True):
        W = loads[k]
        j = d[h]
        if p > len(W):
            return False
        W.sort()
        for n in range(p):
            W[n] += j + 1 + w // p
    return all((max(W) <= k for W, k in zip(loads, K)))

def fill(a, b, t, variant=0, D=None):
    M, K, d, e, X = D or graph(a, b, t)
    X = X[:]
    edges = []
    seed = variant // 16
    sources = sorted((i for i in range(a) if d[i] > 0), key=lambda i: (-d[i], (i * (1 if seed % 2 == 0 else -1) + seed // 2) % a))
    cap = sum((M[i] * d[i] for i in sources))
    F = [cap - M[i] * d[i] - M[i - 1] * d[i - 1] for i in range(a)]

    def score(k):
        if variant & 1:
            return (X[k] * cap // max(1, F[k]), X[k])
        return (X[k], -F[k])
    for h in sources:
        j = d[h]
        p = j + 1
        left = M[h]
        for k in range(a):
            if k not in (h, (h + 1) % a):
                F[k] -= j * M[h]
        while left >= p:
            k = max((i for i in range(a) if i != h and i != (h + 1) % a), key=score)
            if X[k] <= 0:
                break
            q = min(left, max(p, (X[k] + (j - 1 if variant & 2 else 0)) // j))
            if variant & 4 and X[k] - j * q == 1 and (q >= p + 1):
                q -= 1
            if 0 < left - q < p:
                q = left - p if left >= 2 * p and (not variant & 8) else left
            X[k] -= j * q
            left -= q
            while q >= 2 * p:
                edges.append((h, k, p, 0))
                q -= p
            edges.append((h, k, q, 0))
    if max(X) > 0:
        return None
    if not packet_slots(a, M, K, e, d, edges):
        return None
    return edges

def verify(a, b, t, D, edges):
    """Recompute margins and slot assignments on an unmodified owner table."""
    M = D[0]
    assert len(M) == a and sum(M) == ceil(a * b * (a + b - 2 + t), 2 * (a + b - 2) + t)
    M, K, d, e, X = gen_graph(a, b, t, M)
    assert min(M) > 0 and min(K) > 0 and (min(d) >= 0) and (min(e) > 0)
    used = [0] * a
    slots = [[0] * eg for eg in e]
    for h, k, p, w in sorted(edges, key=lambda edge: -d[edge[0]]):
        assert 0 <= h < a and 0 <= k < a and (k not in (h, (h + 1) % a))
        assert 1 <= d[h] and d[h] + 1 <= p <= e[k] and (w == 0)
        used[h] += p
        X[k] -= d[h] * p
        slots[k].sort()
        for i in range(p):
            slots[k][i] += d[h] + 1
    assert all((x <= y for x, y in zip(used, M))) and max(X) <= 0
    assert all((max(v) <= k for v, k in zip(slots, K)))

def discover(a, b, t):
    for lim in [16, 32 * a]:
        for k in [0, a // 6, 1, 2, 3]:
            D = tilt(a, b, t, k) if k else graph(a, b, t)
            if D is None:
                continue
            for seed in range(lim):
                edges = fill(a, b, t, seed, D)
                if edges is not None:
                    verify(a, b, t, D, edges)
                    return (D[0], edges)
    raise ValueError((a, b, t))
joint = ((12, 36), (15, 19), (17, 27), (19, 23))

def replay():
    import hashlib
    digest = hashlib.sha256()
    count = Counter()
    checks = []
    packets = 0
    for a in range(9, 200):
        bound = (4 * a - 1) * a if a < 25 else 1999
        for b in range(a, bound + 1):
            assert b < a + b + 2 < (a - 1) * (b - 1)
            flag = early(a, b, 4)
            if not flag and prop(a, b, 4, graph(a, b, 4)) == 'transport':
                flag = 'balanced'
            if not flag and prop(a, b, 4, tilt(a, b, 4, a // 6)) == 'transport':
                flag = 'tilt'
            if not flag and (a, b) in joint:
                flag = 'joint'
                checks.append((a, b))
            if not flag:
                M, edges = discover(a, b, 4)
                digest.update((str((a, b, M, edges)) + '\n').encode('ascii'))
                flag = 'packets'
                packets += len(edges)
            count[flag] += 1
    assert tuple(checks) == joint
    print('t=4 finite total', sum(count.values()), sorted(count.items()))
    print('joint inputs', checks)
    print('packet records', packets, 'SHA256', digest.hexdigest())
if __name__ == '__main__':
    assert __debug__
    replay()
