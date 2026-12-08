"""Exact arithmetic controls; none of these fixtures asserts an E solution."""
from functools import lru_cache
from math import gcd, prod
import json


def factors(n):
    out = {}
    d = 3
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


@lru_cache(None)
def order(n):
    """Successive modular powers, with no totient/factor reduction."""
    assert n > 1 and n % 2
    x, s = 2 % n, 1
    while x != 1:
        x = 2 * x % n
        s += 1
        assert s <= n
    return s


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def vp(n, q):
    t = 0
    while n % q == 0:
        t += 1
        n //= q
    return t


counts = dict(denominators=0, prime_tests=0, radical_tests=0,
              rational_cycles=0, pure_steps=0, translations=0,
              residue_orbits=0)
seen_orbits = set()


def denominator(B):
    fs = factors(B)
    s = order(B)
    n = (1 << s) - 1
    good = []
    for q, t in fs.items():
        lift = order(B * q)
        exact = vp(n, q) == t
        assert lift in (s, q * s)
        assert exact == (lift == q * s)
        assert exact == (pow(2, s, B * q) != 1)
        counts['prime_tests'] += 1
        if exact:
            good.append(q)
    saturated = order(B * prod(fs)) == s
    assert saturated == (not good)
    counts['radical_tests'] += 1
    counts['denominators'] += 1
    return s, good


def cycle(A, B, s, good):
    assert 0 < A < B and A % 2 and gcd(A, B) == 1
    a, height, C, hs = A, 0, 0, []
    while True:
        h = v2(a + B)
        C += 1 << height
        height += h
        hs.append(h)
        a = (a + B) >> h
        assert a % 2 and 0 < a < B and gcd(a, B) == 1
        assert height <= s
        if a == A:
            break
    assert height == s
    assert C * B == ((1 << s) - 1) * A
    modulus = 1 << (s + 1)
    p0 = A * pow(B, -1, modulus) % modulus
    p = p0
    for h in hs:
        assert v2(p + 1) == h
        p = (p + 1) >> h
    assert p * (1 << s) == p0 + C
    for q in good:
        assert C % q != 0
        assert (p - p0 - C) % q == 0
        key = (q, C % q)
        if key not in seen_orbits:
            residues = {(j * C) % q for j in range(q)}
            assert len(residues) == q and 0 in residues
            seen_orbits.add(key)
            counts['residue_orbits'] += 1
        counts['translations'] += 1
    counts['rational_cycles'] += 1
    counts['pure_steps'] += len(hs)


for B in range(3, 402, 2):
    s, good = denominator(B)
    for A in range(1, B, 2):
        if gcd(A, B) == 1:
            cycle(A, B, s, good)

fixtures = []
for B in (3 * 1093, 3 * 3511, 3 * 7 * 3511, 3 * 5 * 3511):
    s, good = denominator(B)
    for A in sorted({1, 7, 11, B - 2}):
        if gcd(A, B) == 1:
            cycle(A, B, s, good)
    fixtures.append(dict(B=B, order=s, good=good, saturated=not good))

print(json.dumps(dict(status='PASS', scope='arithmetic controls, not E witnesses',
                      counts=counts, fixtures=fixtures), sort_keys=True))
