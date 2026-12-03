"""Check the five-source endpoint congruence and its hypotheses on known examples."""
from math import isqrt, prod
from verify_tip_identity import factors

KNOWN = (6, 60, 90, 87360, 146361946186458562560000)


def valuation(n, prime):
    v = 0
    while n % prime == 0:
        n //= prime
        v += 1
    return v


def prime_sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[0:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            count = (limit - p * p) // p + 1
            prime[p * p::p] = bytes(count)
    return prime


def check(b, length, e):
    v = valuation(b - 1, 2) + length
    nu = valuation(e, 2)
    assert 0 <= length <= 2
    if length == 0:
        assert v >= nu + 2
    else:
        assert v == nu + 1


def test_local():
    limit = 25000
    prime = prime_sieve(limit)
    counts = [0] * 3
    for b in range(3, limit + 1, 2):
        if not prime[b] or (b + 1) % 5:
            continue
        c, length = b, 0
        while c <= limit and prime[c]:
            residue = 1
            for e in range(1, 257):
                residue = 5 * residue % c
                if residue == c - 1:
                    check(b, length, e)
                    counts[length] += 1
            c, length = 2 * c - 1, length + 1
    assert min(counts) > 0
    print('Prime chains with endpoint <= 25000, 1 <= e <= 256, by length:', counts)


def test_known(n):
    blocks = factors(n)
    assert prod(p**k + 1 for p, k in blocks.items()) == 2*n
    e = blocks.get(5, 0)
    if e == 0 or any(k != 1 for p, k in blocks.items() if p not in (2, 5)):
        return 'outside two-source singleton support'
    ordinary = set(blocks) - {2, 5}
    matched = []
    for b in sorted(ordinary):
        if (b + 1) % 5 or (b + 1) // 2 in ordinary:
            continue
        c, length = b, 0
        while 2 * c - 1 in ordinary:
            c, length = 2 * c - 1, length + 1
        if (pow(5, e, c) + 1) % c == 0:
            check(b, length, e)
            if e % 2 and 3 in ordinary:
                assert valuation(b + 1, 5) % 2 == 0
            matched.append((b, c, length))
    return matched


if __name__ == '__main__':
    test_local()
    for n in KNOWN:
        print(n, test_known(n))
