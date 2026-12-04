"""Exact finite capacity profiles. Large exponents are used only in modular powers."""
from collections import Counter
from fractions import Fraction
from itertools import count
from math import isqrt, lcm, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factor(n):
    f = Counter()
    i = 2
    while i * i <= n:
        while n % i == 0:
            f[i] += 1
            n //= i
        i = 3 if i == 2 else i + 2
    if n > 1:
        f[n] += 1
    return f


def controls():
    known = (6, 60, 90, 87360, 146361946186458562560000)
    for n, m in zip(known, (1, 1, 1, 2, 7)):
        f = factor(n)
        incoming = Counter()
        for p, t in f.items():
            incoming.update(factor(p ** t + 1))
        anchors = sum(p > 2 and (t > 1 or (p+1)//2 == 2 or not prime((p+1)//2))
                      for p, t in f.items())
        assert anchors == m and incoming == f + Counter({2: 1})
        print("known", n, "anchors", m, "all capacities exact")


def verify(a, length, root_factors):
    assert prod(root_factors) == 2**a+1 and all(map(prime, root_factors))
    small = {3, 5, 7, 11, 13}
    seed = {3, 5, 7, 13}  # odd blocks of 87360
    chosen = []
    relative = Fraction(64, 65)  # odd product of seed / 2
    for _ in range(length):
        lo = max(chosen[-1] + 2 if chosen else 67, int(relative / (1-relative)) + 1)
        for p in count(lo + (67-lo) % 136, 136):
            if prime(p) and all((p+1) % q for q in small | set(chosen)) and relative*(p+1)<p:
                break
        chosen.append(p)
        relative *= Fraction(p+1, p)
    single = seed | set(chosen)
    incoming = Counter(root_factors)
    for p in single:
        incoming.update(factor(p+1))
    assert set(incoming) & small == seed and all(incoming[p] == 1 for p in seed)
    assert not set(chosen) & set(incoming)
    generic = set(incoming) - single - {2}
    fillers_needed = a + 1 - incoming[2] - len(generic) - len(chosen)
    assert fillers_needed >= 0
    for r in count(19, 2):
        if fillers_needed == 0:
            break
        if r not in generic | single and prime(r):
            generic.add(r)
            fillers_needed -= 1
    helpers = {}
    for p in chosen:
        others = (small | single | generic | helpers.keys()) - {p}
        for k in count(2, 4):
            z = k*p-1
            if (z in others or not prime(z) or k % p == 0
                    or any((z**3+1) % q == 0 for q in others)
                    or any((h**3+1) % z == 0 for h in helpers)):
                continue
            break
        helpers[z] = p
        assert z % 4 == 1 and (z**3+1) % p == 0 and (z**3+1) % p**2 != 0
        incoming[p] += 1
        incoming[2] += 1
    support = single | generic | helpers.keys()
    exponent = lcm(*(p-1 for p in support | small))
    assert exponent % 2 == 0 and exponent >= 16
    for h in generic:
        for q in support | small:
            assert (pow(h, exponent, q)+1) % q != 0
        assert pow(h, exponent, 4) == 1
    incoming[2] += len(generic)
    assert incoming[2] == a+1 and all(incoming[p] == 1 for p in single)
    assert all(incoming.get(p, 0) <= exponent for p in generic)
    assert all(incoming.get(p, 0) == 0 for p in helpers)
    assert all(incoming.get(p, 0) == int(p in seed) for p in small)
    assert 17 in generic and all((p+1) % 17 == 0 for p in chosen)
    assert all((set(factor(p+1)) - {2}) <= generic for p in chosen)
    basic = 2 * relative * (1 + Fraction(1, 2**a))
    basic *= prod(1 + Fraction(1, z**3) for z in helpers)
    ceiling = basic * prod(1 + Fraction(1, p**16) for p in generic)
    assert basic < ceiling < 2
    denominator = int(1/(2-basic))
    assert denominator > 0 and 2-basic <= Fraction(1, denominator)
    m = len(generic) + len(helpers) + sum((p+1)//2 == 2 or not prime((p+1)//2) for p in single)
    print("a", a, "anchors", m, "small capacity radius 13, least repeated", min(generic | helpers.keys()),
          "distinct leaf suppliers to 17", len(chosen), "0 < 2-A <= 1/" + str(denominator))


if __name__ == '__main__':
    controls()
    verify(42, 5, [5,13,29,113,1429,14449])
    verify(66, 10, [5,13,397,2113,4327489,312709])
    verify(102, 14, [5,13,137,409,953,3061,13669,26317,1326700741])
