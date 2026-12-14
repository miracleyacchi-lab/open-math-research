#!/usr/bin/env python3
"""Exact rational certificate; no upper bound on n or its exponents."""
from fractions import Fraction as F
from math import isqrt, prod

B = 100_000
spf = list(range(B + 2))
for i in range(2, isqrt(B + 1) + 1):
    if spf[i] == i:
        for j in range(i*i, B + 2, i):
            if spf[j] == j:
                spf[j] = i
primes = [p for p in range(3, B+1, 2) if spf[p] == p and p != 5]

def children(p):
    x, out = p+1, []
    for q in (2, 5):
        while x % q == 0:
            x //= q
    while x > 1:
        q = spf[x]
        x //= q
        out.append(q)
    return out

C = {p: children(p) for p in primes}
S0 = F(55, 36)
m = 1
while 2*m <= B+1:
    x, h, w = 2*m, 1, 0
    z = m
    while z > 1:
        z //= 5
        w += 1
    while x <= B+1:
        if (h+w) % 2:
            S0 -= F(2, x)
        x, h = 2*x, h+1
    m *= 5
assert S0 == F(271369, 2304000000)
s = F(1, B)
S = S0 + F(5,3)*s/(1-s)
assert S < 1
source = (1+F(1,2**10))*(1+F(1,5**6))/(1-s*s)
T = F(B+2, B)

def build(r, forced=None):
    # Each entry: all proper descendant supplier assignments,
    # smallest descendant leaf, abundance along its canonical path.
    roots = {13, 3} if r is None else {13}
    known = {7:13} if r is None else {7:13, 3:r}
    known.update(forced or {})
    V = {}
    for p in primes:
        if p > 3 and p % 3 != 1 and p != r:
            continue
        D, leaf, tail = {}, p, F(1)
        for q in C[p]:
            if q in roots or known.get(q,p) != p or q not in V or q in D:
                break
            E, l, f = V[q]
            if D.keys() & E.keys() or q in E:
                break
            D[q] = p
            D.update(E)
            if l < leaf:
                leaf, tail = l, f
        else:
            V[p] = (D, leaf, F(p+1,p)*tail)
    return V, roots, known

def bound(V, roots, known):
    best = {}
    for p, (_, leaf, path) in V.items():
        if p in known:
            q = known[p]
            if q not in V or V[q][1] == leaf:
                continue
            # Its forced parent belongs to a different canonical path.
            v = path
        else:
            v = path if p in roots else path*T
        best[leaf] = max(best.get(leaf, F(1)), v)
    return source*prod(best.values())/(1-S)

def up(x):
    y = 10**9*x
    return (y.numerator+y.denominator-1)//y.denominator

base = bound(*build(None))
large = base*F(302,300)
assert base < 2 and large < 2
print('tail', S0.numerator, S0.denominator)
print('base', up(base), 'large', up(large))
left = []
for r in primes:
    if r > 300:
        break
    if r % 3 != 2 or C[r].count(3) != 1:
        continue
    V, _, _ = build(r)
    if r not in V:
        print(r, 'invalid')
        continue
    V2, roots, known = build(r, V[r][0])
    assert r in V2
    cap = bound(V2, roots, known)
    print(r, up(cap))
    if cap >= 2:
        left.append(r)
assert left == [11,23,29,47,59]
assert pow(2,14,29)==28 and pow(2,2,29)!=28
assert pow(2,14,113)==112 and pow(5,7,29)==28
assert 2**14+1 == 5*29*113 and 2**10+1 == 25*41
assert 5**2+1 == 2*13 and 41+1 == 2*3*7
print('survivors', *left)
print('PASS')
