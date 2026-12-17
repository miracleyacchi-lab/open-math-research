#!/usr/bin/env python3
"""Exact finite diagnostics for the 2-adic reduction and genus lower bound."""
from math import gcd


def polys(limit):
    """Return F_i = X*(2*t_i^2-t_i), coefficients low to high."""
    t0, t1 = [0], [1]
    result = {}
    for i in range(2, limit + 1):
        t2 = [0] * (len(t1) + 1)
        t2[0] = 1
        for k, c in enumerate(t1):
            t2[k] -= 2*c
            t2[k+1] += c
        for k, c in enumerate(t0):
            t2[k] -= c
        t0, t1 = t1, t2
        f = [0]*(2*len(t1))
        for a,u in enumerate(t1):
            for b,v in enumerate(t1):
                f[a+b+1] += 2*u*v
            f[a+1] -= u
        assert len(f) == 2*i and f[-1] == 2 and f[i] % 2 == 1
        assert all(c % 2 == 0 for c in f[i+1:])
        result[i] = f
    return result


def v2(c):
    assert c != 0
    c = abs(c)
    return (c & -c).bit_length()-1


def main():
    fs = polys(80)
    pairs = checked_coeffs = 0
    for i, fi in fs.items():
        N = 2*i-1
        r = i-1
        while r % 2 == 0:
            r //= 2
        for j in range(i+1, 81):
            M = 2*j-1
            E = (i-1)*M
            # pi^E=2; evaluate pi^(iM)F_i(pi^-M X)
            # and pi^(iM)F_j(pi^-N Y). Only valuation zero terms survive.
            for f, scale, surviving in ((fi, M, {i,N}), (fs[j], N, {M})):
                actual = set()
                for k,c in enumerate(f):
                    if c == 0:
                        continue
                    v = E*v2(c)+i*M-scale*k
                    assert v >= 0
                    if v == 0:
                        actual.add(k)
                    checked_coeffs += 1
                assert actual == surviving, (i,j,actual,surviving)
            A, B = gcd(M,i), gcd(M,N)
            twice_g = 2+r*(M-1)-A-B
            assert twice_g % 2 == 0 and twice_g >= 4
            assert twice_g >= 0 and 3*twice_g >= M+3
            pairs += 1
    print(f'polynomial_cases={len(fs)}\nindex_pairs={pairs}\nnonzero_coefficient_valuations={checked_coeffs}\nPASS')


if __name__ == '__main__':
    main()
