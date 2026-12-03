"""Exact arithmetic for the coupled signed 5-adic digit bounds (Python 3)."""

from math import isqrt, prod


def signed_factors(f, modulus):
    chi = 1 if f % 8 in (1, 7) else -1
    x = pow(2, f, modulus)
    y = pow(2, (f + 1) // 2, modulus)
    return (x - chi*y + 1) % modulus, (x + chi*y + 1) % modulus


def lift_q(f, modulus):
    """Given D(f)=-1 mod m, find the unique lift at 5m; m is a power of 5."""
    next_modulus = 5 * modulus
    candidates = []
    for digit in range(5):
        g = f + 8 * modulus * digit
        _, charged = signed_factors(g, 5 * next_modulus)
        if (charged + 5) % (5 * next_modulus) == 0:
            candidates.append(g)
    assert len(candidates) == 1

    # Independent digit from y^2 + 2 chi y + 12 = 0, y=2^((f+1)/2).
    # 16^m = 1+15m (mod 25m). Its digit step is 3*(5m).
    chi = 1 if f % 8 == 1 else -1
    y = pow(2, (f + 1) // 2, 5 * next_modulus)
    residual = (y*y + 2*chi*y + 12) % (5 * next_modulus)
    assert residual % next_modulus == 0
    derivative = 6 * y * (y + chi)
    digit = -(residual // next_modulus) * pow(derivative, -1, 5) % 5
    g = f + 8 * modulus * digit
    assert g == candidates[0]
    return g


def companion_residue(q, sign, modulus):
    nonfive, charged = signed_factors(q, 5 * modulus)
    assert (charged + 5) % (5 * modulus) == 0
    residue = (sign * nonfive - 1) * pow(12*q, -1, modulus) % modulus

    # Check separately using y and the identity N(q) = C(q)-2 chi y.
    chi = 1 if q % 8 == 1 else -1
    y = pow(2, (q+1)//2, modulus)
    assert (1 + 12*q*residue - sign*(-5 - 2*chi*y)) % modulus == 0
    return residue


def digit_bound(C, brute=False):
    """Every exceptional q with M2 <= C*q has q <= reported upper bound."""
    K = (C-1)//42   # M2 >= 7*(6qk+1) forces 42k<C.
    maximum, witness, highest = 0, None, 0
    brute_max = 0
    for r in (1, 3):
        q, m, h = r, 1, 0
        older = {1: 0, -1: 0}
        unprocessed = {sign: set(range(1, K + 1)) for sign in (-1,1)} if brute else {}
        while any((a or m) <= K for a in older.values()):
            h += 1
            q = lift_q(q, m)
            residues = {}
            for sign in (-1, 1):
                a = companion_residue(q, sign, 5 * m)
                residues[sign] = a
                assert a % m == older[sign]

                # Least positive k matching the previous digits and failing h.
                first = older[sign] or m
                if first % (5*m) == a:
                    first += m
                b = 2*((h-1)//2)
                if first <= K:
                    # Some root other than p* has even w<h, and
                    # 5^w >= (6q+1)(6qk+1)/(Cq) > 36qk/C.
                    bound = (C*5**b-1)//(36*first)
                    if bound > maximum:
                        maximum = bound
                        witness = (r, sign, h, first, b)
                if brute:
                    rejected = {k for k in unprocessed[sign] if k % (5*m) != a}
                    if rejected:
                        assert min(rejected) == first
                        for k in rejected:
                            brute_max = max(brute_max, (C*5**b-1)//(36*k))
                    unprocessed[sign] -= rejected
            older, m = residues, 5*m
        if brute:
            assert all(not group for group in unprocessed.values())
        highest = max(highest, h)
    if brute:
        assert maximum == brute_max
    return maximum, witness, highest


def controls():
    # Exhaust all 125 representatives on each mod-8 branch at depth 3.
    for r in (1, 3):
        m, q = 1, r
        for _ in range(3):
            q = lift_q(q, m)
            m *= 5
            hits = [f for f in range(r, 8*m, 8)
                    if (signed_factors(f,5*m)[1]+5) % (5*m) == 0]
            assert hits == [q]
            for sign in (-1,1):
                k = companion_residue(q, sign, m)
                assert [t for t in range(m)
                        if (sign*signed_factors(q,m)[0]-1-12*q*t) % m == 0] == [k]

    unitary = {
        6: {2:1,3:1},
        60: {2:2,3:1,5:1},
        90: {2:1,3:2,5:1},
        87360: {2:6,3:1,5:1,7:1,13:1},
        146361946186458562560000: {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1},
    }
    for n, fac in unitary.items():
        for p in fac:
            assert all(p % d for d in range(2, 1 + isqrt(p)))
        assert prod(p**e for p,e in fac.items()) == n
        assert prod(1 + p**e for p,e in fac.items()) == 2*n
        # The odd-e H2 branch under study assumes at least e=41.
        assert fac.get(5,0) < 41


if __name__ == '__main__':
    controls()
    print("C | max q allowed by coupled digits | (r, sign, h, k, b) | max depth")
    for C in (100, 1000, 10**4, 10**6, 10**9, 10**12, 10**18, 10**30, 10**100):
        limit, witness, depth = digit_bound(C, brute=C <= 10**6)
        print(C, limit, witness, depth, sep=" | ")
    print("KNOWN_FIVE_AND_COUPLED_DIGITS_PASS")
