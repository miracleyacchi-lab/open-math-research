"""Check the full residue period of the second nonfavorable prime layer.

For fixed f mod 8, the numerator C_f modulo 5*m is periodic modulo
8*m when m is a power of 5: Euler's period for 2 mod 5*m divides 4*m.
We only test ratios through the unit denominators U(f) = C_f/5.
"""
from math import gcd


def charged(f, modulus):
    chi = 1 if f % 8 in (1, 7) else -1
    large = 5 * modulus
    numerator = (pow(2, f, large) + chi * pow(2, (f + 1)//2, large) + 1) % large
    assert numerator % 5 == 0
    return numerator // 5


def verify():
    modulus = 625
    counts = 0
    residual = []
    for q in range(8*modulus):
        if q % 40 not in (3, 9, 27):
            continue
        counts += 1
        first = charged(q, modulus)
        assert gcd(first, modulus) == 1
        second = charged(q*q, modulus) * pow(first, -1, modulus) % modulus
        if second in (1, modulus-1):
            residual.append((q, first, 1 if second == 1 else -1))
            assert first not in (1, modulus-1)
    assert counts == 375
    assert residual == [(1283, 61, -1), (3147, 584, 1), (3849, 199, -1)]
    print('second_layer_period=5000 residues=375 residual=', residual)


if __name__ == '__main__':
    verify()
