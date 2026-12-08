from fractions import Fraction
from math import gcd, isqrt
import json


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def order(b):
    return next(j for j in range(1, b) if pow(2, j, b) == 1)


words = returns = exact_prefixes = 0
for b in range(3, 62, 2):
    l = order(b)
    M = 2**l
    for s in range(3, 32, 2):
        if s == 5 or not prime(s):
            continue
        for a in range((s - 1)*b + 2, s*b, 2):
            if gcd(a, b) != 1:
                continue
            r = s*b-a
            C = (M-1)*r//b
            assert b*C == (M-1)*r and C % 2 == 1
            q = s
            for k in range(1, s+1):
                q = M*q-C
                assert b*q == a*M**k+r
                if q % s == 0:
                    assert q > s
                    break
            else:
                raise AssertionError('no return')
            words += 1
            returns += k
for a in range(1, 19):
    n = 2**a+1
    # Trial-division factorization and primality; independent of SymPy.
    u = n
    roots = []
    d = 3
    while d*d <= u:
        if u % d == 0:
            roots.append(d)
            while u % d == 0:
                u //= d
        d += 2
    if u > 1:
        roots.append(u)
    for q in roots:
        if q == 5:
            continue
        assert prime(q)
        B = n//q
        p = q
        H = 0
        while True:
            h = ((p+1)&-(p+1)).bit_length()-1
            child = (p+1)//2**h
            if child == 5 or not prime(child):
                break
            p = child
            H += h
            A = 2**(a-H)
            assert Fraction(q, 2**H)-Fraction(A, B) == Fraction(1, B*2**H)
            if B > 1:
                l = next(j for j in range(1, 2*a+1) if pow(2, j, B) == 1)
                assert H < p*l
            else:
                assert H < order(p)
            exact_prefixes += 1
print(json.dumps({'phase_words': words, 'modular_return_steps': returns,
                  'exact_source_prefixes': exact_prefixes}, sort_keys=True))
