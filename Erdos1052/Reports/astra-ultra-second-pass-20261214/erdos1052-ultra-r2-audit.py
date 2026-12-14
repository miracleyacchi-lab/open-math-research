"""Additional exact checks for the odd-hub truncated cyclotomic argument.

Python 3.10+, stdlib. The independent existing 12-row certificate also needs
to be run as described in the paper; this file does not replace it.
"""
from fractions import Fraction as F
from math import prod, gcd


def check(ok):
    if not ok:
        raise ValueError("arithmetic mismatch")


def factors(n):
    out = {}
    q = 2
    while q * q <= n:
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
        q += 1
    if n > 1:
        out[n] = 1
    return out


def divisors(n):
    ds = [1]
    for q, k in factors(n).items():
        ds = [d * q**j for d in ds for j in range(k + 1)]
    return sorted(ds)


def val(n, p):
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a


lam = F(159, 100)
for i in range(12):
    check(7 * 2**(i % 2) * 3**(i // 2) + 24 <= 31 * lam**i)
check(F(32, 23) * F(4, 3) < 2)
check(F(16, 7) / (1 - F(3, 7)) == 4)

# Check the exact cyclotomic recursions and scale bounds on a regression set.
packets = pairs = 0
for beta in (3, 5, 7, 11, 13):
    for b in (1, 2, 4, 8):
        Q = {}
        for d in range(1, 102, 2):
            rad = prod(factors(d))
            m = b * d // rad
            degree = m * prod(q - 1 for q in factors(d))
            quotient, rem = divmod(beta**(b*d) + 1, prod(Q[e] for e in divisors(d) if e < d))
            check(not rem)
            Q[d] = quotient
            f = F(quotient, beta**degree)
            check(f <= F(32, 23))
            if m >= 2:
                check(F(7, 8) <= f <= F(8, 7))
                check(abs(f - 1) * beta**m <= F(9, 7))
            packets += 1
        for q in (3, 5, 7, 11, 13):
            Qq = {}
            for d in range(1, 102 // q + 1, 2):
                if q * d > 101:
                    break
                Qq[d], rem = divmod(beta**(b*q*d) + 1, prod(Qq[e] for e in divisors(d) if e < d))
                check(not rem)
                if d % q:
                    check(Q[d] * Q[d*q] == Qq[d])
                    pairs += 1

# Known solutions: check the complete-source group for each repeated odd hub.
# For three solutions there is no repeated odd hub; only check the UPN balance.
examples = [
    {2: 1, 3: 1},
    {2: 2, 3: 1, 5: 1},
    {2: 1, 3: 2, 5: 1},
    {2: 6, 3: 1, 5: 1, 7: 1, 13: 1},
    {2: 18, 3: 1, 5: 4, 7: 1, 11: 1, 13: 1, 19: 1, 37: 1, 79: 1,
     109: 1, 157: 1, 313: 1},
]
summaries = []
for ex in examples:
    n = prod(p**e for p, e in ex.items())
    check(prod(p**e + 1 for p, e in ex.items()) == 2*n)
    hubs = {p for p in ex if p == 2 or ex[p] > 1}
    for beta in hubs - {2}:
        N = ex[beta]
        check(N & (N - 1) == 0)
        m = N
        Q = beta**N + 1
        pending = [Q]
        ordinary = []
        M = 1
        W = 0
        while pending:
            for p, e in factors(pending.pop()).items():
                if p == beta:
                    W += e
                elif p in hubs:
                    M *= p**e
                else:
                    check(p in ex and e == 1 and p not in ordinary)
                    ordinary.append(p)
                    pending.append(p + 1)
        ordinary.sort()
        ell = len(ordinary)
        z = N - W
        check(z >= 1 and m <= 31 * z * lam**ell)
        check(Q * prod(F(p + 1, p) for p in ordinary) == M * beta**W)
        Qi, zi = M, z
        for i, p in enumerate(ordinary):
            h = val(p + 1, beta)
            Mi = (p + 1) // beta**h
            check(Qi % Mi == 0 and gcd(Qi, beta) == 1)
            if zi < m:
                delta = Qi - beta**zi
                check(delta > 0 and delta * (p + 1) <= 4 * ell * beta**zi)
            Qi = (Qi // Mi) * p
            zi += h
        check(zi == N and Qi == Q)
        summaries.append((beta, N, M, z, ell))
check(summaries == [(3, 2, 4, 1, 1), (5, 4, 128, 3, 3)])
print("PASS initial=12 packets=%d pairs=%d UPN=%d groups=%s" %
      (packets, pairs, len(examples), summaries))

