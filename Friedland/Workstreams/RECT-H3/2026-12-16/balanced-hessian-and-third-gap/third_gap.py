#!/usr/bin/env python3
"""Third gap: exhaust the finite complement and verify every recovered packet table."""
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

def T3(a, b, t):
    """Sufficient analytic mixed-class gate (also used pointwise)."""
    M, K, d, e, X = graph(a, b, t)
    assert a >= 8 and min(M) > 0 and (min(K) > 0) and (min(e) > 0) and (min(d) >= 0)
    if min(X) < 0:
        return 'neg'
    if min(d) != 1 or max(d) != 2:
        return 'bad'
    T = sum((m * j for m, j in zip(M, d)))
    sig = T - sum(X)
    assert sig >= 0 and sig == (a + b - 2) * sum(M) - (a + b - 2 + t) * (a * b - sum(M))
    N2 = sum((m for m, j in zip(M, d) if j == 2))
    Z = [x + (i + 1) * sig // a - i * sig // a for i, x in enumerate(X)]
    q = [z * N2 // T for z in Z]
    k = N2 - sum(q)
    idx = sorted(range(a), key=lambda i: Z[i] * N2 % T, reverse=True)
    for i in idx[:k]:
        q[i] += 1
    Q = {1: [z - 2 * y for z, y in zip(Z, q)], 2: q}
    for j in (1, 2):
        S = [m for m, u in zip(M, d) if u == j]
        n = len(S)
        p = j + 1
        cost = 2 * j + 1
        assert sum(S) == sum(Q[j])
        if n < 4:
            return 'few'
        if min(e) < 2 * j + 1:
            return 'pp'
        if min(S) < cost * (ceil(a, n) + 1) or min(Q[j]) < 2 * cost:
            return 'sm'
        if sum(S) - cost * (a + n - 1) < max(max(S) + 2 * max(Q[j]), 2 * max(S) + max(Q[j])):
            return 'hall'
    if not all((2 * ceil(x, z) + 3 * ceil(y, z) <= k for x, y, z, k in zip(Q[1], Q[2], e, K))):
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

def fill(a, b, t, variant=0):
    """Discovery only. Any table used is checked independently below."""
    M, K, d, e, X = graph(a, b, t)
    edges = []
    seed = variant // 16
    sources = sorted((i for i in range(a) if d[i] > 0), key=lambda i: (-d[i], (i * (1 if seed % 2 == 0 else -1) + seed // 2) % a))
    if (a, b, t) == (18, 77, 3):
        sources = [7, 8, 17, 16, 1, 9, 3, 2, 10, 6, 5, 13, 4, 14, 12, 15, 11, 0]
    if (a, b, t) == (14, 43, 3):
        M[12] -= 4
        X[1] -= 12
        edges.append((12, 1, 4, 4))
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

def verify(a, b, t, edges):
    """Check a certificate on original margins; no reliance on the discovery algorithm."""
    M, K, d, e, X = graph(a, b, t)
    U = [max(0, -X[(h + 1) % a]) for h in range(a)]
    used = [0] * a
    spent = [0] * a
    supplied = [0] * a
    assert min(M) > 0 and min(K) > 0 and (min(d) >= 0) and (min(e) > 0)
    for h, k, p, w in edges:
        assert 0 <= h < a and 0 <= k < a and (k not in (h, (h + 1) % a))
        assert 1 <= d[h] and d[h] + 1 <= p <= e[k]
        assert w == 0 or (d[h], p, w) == (2, 4, 4)
        used[h] += p
        spent[h] += w
        supplied[k] += d[h] * p + w
    assert all((x <= y for x, y in zip(used, M)))
    assert all((x <= y for x, y in zip(spent, U)))
    assert all((x >= y for x, y in zip(supplied, X)))
    assert packet_slots(a, M, K, e, d, edges)
joint = ((9, 9), (10, 10), (11, 16), (12, 12), (12, 14), (19, 22), (20, 20), (24, 24))

def replay():
    import hashlib
    digest = hashlib.sha256()
    count = Counter()
    checks = []
    packets = 0
    for a in range(9, 116):
        bound = (3 * a - 1) * (2 * a - 1) // 2 if a < 25 else 695
        for b in range(a, bound + 1):
            assert b < a + b + 1 < (a - 1) * (b - 1)
            flag = early(a, b, 3)
            if not flag and T3(a, b, 3) == 'transport':
                flag = 'transport'
            if not flag and (a, b) in joint:
                flag = 'joint'
                checks.append((a, b))
            if not flag:
                for v in range(32 * a):
                    edges = fill(a, b, 3, v)
                    if edges is not None:
                        break
                assert edges is not None, (a, b)
                verify(a, b, 3, edges)
                digest.update((str((a, b, edges)) + '\n').encode('ascii'))
                flag = 'packets'
                packets += len(edges)
            count[flag] += 1
    assert tuple(checks) == joint
    print('t=3 finite total', sum(count.values()), sorted(count.items()))
    print('joint inputs', checks)
    print('packet records', packets, 'SHA256', digest.hexdigest())
if __name__ == '__main__':
    assert __debug__
    replay()
