"""Complete one missing anchor run from an exact complementary abundancy."""
from fractions import Fraction as F
from math import prod

from verify_three_runs import exponent_at_base, prime, v_two, valid_anchor


def complete_run(a, prefix):
    """Yield (x, exponent, consecutive prime labels) for this exact complement."""
    n = 2 ** a * prod(p ** e for p, e in prefix.items())
    sigma = (2 ** a + 1) * prod(p ** e + 1 for p, e in prefix.items())
    target = F(2 * n, sigma)
    r, s = target.numerator, target.denominator
    if r <= s or r % 2:
        return
    for l in range(v_two(r)):
        binary = 2 ** l
        if l == 0:
            if r != s + 1 or s < 3:
                continue
            for v in range(1, s.bit_length()):
                # Exact integer vth root, avoiding a factorization of s.
                lo, hi = 1, 1 << ((s.bit_length() + v - 1) // v)
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    if mid ** v <= s:
                        lo = mid
                    else:
                        hi = mid
                if lo ** v == s and prime(lo) and lo not in prefix and valid_anchor(lo, v):
                    yield lo, v, (lo,)
            continue
        denominator = binary * (r - s)
        offset = r * (binary - 1)
        singleton = F(s * binary + offset, denominator)
        above = offset // denominator + 1
        if above % 2 == 0:
            above += 1
        candidates = {above}
        if singleton.denominator == 1:
            candidates.add(singleton.numerator)
        for x in candidates:
            if x < 3 or x % 2 == 0 or not prime(x):
                continue
            residue = denominator * x - offset
            if residue <= 0 or (s * binary) % residue:
                continue
            quotient = s * binary // residue
            v = 1 if quotient == 1 else 1 + exponent_at_base(quotient, x)
            if x ** (v - 1) != quotient or not valid_anchor(x, v):
                continue
            path = tuple(1 + 2 ** j * (x - 1) for j in range(l + 1))
            if any(p in prefix or not prime(p) for p in path):
                continue
            yield x, v, path


def audit_known():
    rows = [
        (1, {3: 1}),
        (2, {3: 1, 5: 1}),
        (1, {3: 2, 5: 1}),
        (6, {3: 1, 5: 1, 7: 1, 13: 1}),
        (18, {3: 1, 5: 4, 7: 1, 11: 1, 13: 1, 19: 1, 37: 1, 79: 1, 109: 1, 157: 1, 313: 1}),
    ]
    for a, powers in rows:
        matched = 0
        for b, t in powers.items():
            if not valid_anchor(b, t):
                continue
            path = [b]
            q = 2 * b - 1
            while q in powers and not valid_anchor(q, powers[q]):
                path.append(q)
                q = 2 * q - 1
            prefix = {p: e for p, e in powers.items() if p not in path}
            assert (b, t, tuple(path)) in list(complete_run(a, prefix))
            matched += 1
        print("solution", 2 ** a * prod(p ** e for p, e in powers.items()),
              "independently reconstructed runs", matched)


if __name__ == "__main__":
    audit_known()
