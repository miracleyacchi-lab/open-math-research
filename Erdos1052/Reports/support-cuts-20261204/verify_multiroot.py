"""Finite checks of the common multiplier congruences; no estimates via sampling."""
from itertools import combinations
from math import isqrt, prod


def primes(limit):
    sieve = bytearray(b'\1') * (limit + 1)
    sieve[:2] = b'\0\0'
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i*i::i] = bytes((limit-i*i)//i+1)
    return [i for i, flag in enumerate(sieve) if flag]


def check(y, length):
    pool = [p for p in primes(y) if y/2 < p]
    products = [prod(row) for row in combinations(pool, length)]
    upper = 2*61*max(products)+1
    divisors = primes(isqrt(upper))
    def prime(n):
        for q in divisors:
            if q*q > n:
                break
            if n % q == 0:
                return False
        return True
    packets = {}
    for k in range(1, 62, 2):
        packets[k] = [p for d in products if (p:=2*k*d+1) % 24 == 11 and prime(p)]
    k = max(packets, key=lambda t: len(packets[t]))
    roots = packets[k]
    assert roots and len(roots) == len(set(roots))
    a = k*prod(pool)
    for p in roots:
        assert a % ((p-1)//2) == 0 and (a//((p-1)//2)) % 2 == 1
        assert pow(2, (p-1)//2, p) == p-1 and pow(2, a, p) == p-1
        assert (p+1) % 3 == 0
    assert pow(2,a,3) == 2 and len(roots) <= sum((p+1)%3==0 for p in roots)
    print('y,L,k,root count,a bits',y,length,k,len(roots),a.bit_length())


if __name__ == '__main__':
    for y, length in [(31,1),(61,2),(101,2),(151,3),(211,3),(281,3)]:
        check(y,length)
