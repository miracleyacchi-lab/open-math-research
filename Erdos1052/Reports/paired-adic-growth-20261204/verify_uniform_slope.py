"""Verify the two finite arithmetic claims used to prove M2 > 10000 s.

On an exceptional prime layer, if M2 <= 10000 q, its distinguished
root is p0 = 1+12kq, with 1 <= k <= 238 and p0 dividing N_q. Every
other root p has 5^w > 36q/10000. Thus at a depth h for which all their
charges w are >= h, every such p is -1 modulo 5^h. The charged part D_q
is -1 modulo 5 (hence has odd root count here), so D_q = -1 modulo 5^h.
The uncharged part N_q is +/-p0 modulo 5^h. Both signs are retained.

For fixed q modulo 8, the exponential terms in C_q modulo 5^(h+1)
depend only on q modulo 8*5^h by Euler's theorem. This verifies that
the ten representatives at h=5 cover all indices in the two exceptional
classes. All modular powers below use exact integer arithmetic.
"""
from itertools import product

SLOPE = 10_000
CUTOFF = 10**8
EXCEPTIONS = (67, 3649)
K_MAX = (SLOPE - 1) // 42


def signed_parts(q, modulus):
    """N_q mod modulus and (C_q/5) mod modulus without forming 2^q."""
    chi = 1 if q % 8 == 1 else -1
    a = pow(2, q, 5 * modulus)
    b = pow(2, (q + 1) // 2, 5 * modulus)
    c = (a + chi * b + 1) % (5 * modulus)
    assert c % 5 == 0
    return (a - chi * b + 1) % modulus, c // 5


def candidates(q, h):
    modulus = 5**h
    binary, charged = signed_parts(q, modulus)
    if charged != modulus - 1:
        return []
    return [(k, sign) for k, sign in product(range(1, K_MAX + 1), (-1, 1))
            if (binary - sign * (1 + 12*k*q)) % modulus == 0]


def verify():
    # If 36*q >= SLOPE*5^4, all other roots have charge >= 5.
    # Test a complete period for indices of the two residual classes at h=5.
    upper = (SLOPE * 5**4 - 1) // 36
    residues = [r + 5000*j for r in EXCEPTIONS for j in range(5)]
    assert 8 * 5**5 == 25_000
    assert all(not candidates(q, 5) for q in residues)

    # Smaller indices with SLOPE*q < M2 are already covered by the absolute
    # cutoff. Enumerate all remaining indices, including composite ones.
    tested_q = tested_tuples = survivors = 0
    for residual in EXCEPTIONS:
        low = CUTOFF // SLOPE + 1
        first = low + (residual - low) % 5000
        for q in range(first, upper + 1, 5000):
            tested_q += 1
            h = 1
            while SLOPE * 5**h <= 36*q:
                h += 1
            for k, _sign in candidates(q, h):
                tested_tuples += 1
                p = 1 + 12*k*q
                chi = 1 if q % 8 == 1 else -1
                n_mod_p = (pow(2, q, p) - chi*pow(2, (q+1)//2, p) + 1) % p
                survivors += n_mod_p == 0
    assert (upper, tested_q, tested_tuples, survivors) == (173611, 65, 67, 0)
    print(f'depth5_residues={len(residues)} upper={upper} '
          f'indices={tested_q} tuples={tested_tuples} divisors={survivors}')


if __name__ == '__main__':
    verify()
