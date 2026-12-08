"""Exact finite regression for the accompanying elementary paper proof.

No case is asserted to be an ExactBalance or H2 solution. The universal results
are proved in PROOF.md, not inferred from these finite checks.
"""
from itertools import combinations
from math import gcd, lcm, prod
import json


def factor(n):
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def order(n):
    phi = n
    for p in factor(n):
        phi = phi // p * (p - 1)
    s = phi
    for p in factor(phi):
        while s % p == 0 and pow(2, s // p, n) == 1:
            s //= p
    return s


def v(n, p):
    assert n != 0
    a = 0
    while n % p == 0:
        a += 1
        n //= p
    return a


def signed_log(J, t):
    sign = 1 if J % 4 == 1 else -1
    z = 0
    for k in range(3, t + 1):
        if pow(5, z, 1 << k) != (sign * J) % (1 << k):
            z += 1 << (k - 3)
    period = 1 << (t - 2)
    if z > period // 2:
        z -= period
    assert pow(5, z, 1 << t) == (sign * J) % (1 << t)
    return sign, z


def main():
    count = dict(denominators=0, order_lifts=0, rational_cycles=0,
                 rational_states=0, cycle_translation_checks=0,
                 parity_cycle_checks=0, signed_logs=0,
                 side_denominators=0, stable_side_denominators=0,
                 order_dependency_edges=0)
    for B in range(3, 1002, 2):
        f = factor(B)
        s = order(B)
        E = (1 << s) - 1
        good = []
        for q, exponent in f.items():
            raised = order(B * q)
            assert raised in (s, q * s)
            assert (raised == q * s) == (v(E, q) == exponent)
            assert (raised == q * s) == (pow(2, s, B * q) != 1)
            if raised == q * s:
                good.append(q)
            count['order_lifts'] += 1
        radical = prod(f)
        assert (not good) == (order(B * radical) == s)
        count['denominators'] += 1
        seen = set()
        for A in range(1, B, 2):
            if gcd(A, B) != 1 or A in seen:
                continue
            x, heights, prefixes = A, [], []
            total, offset = 0, 0
            while x not in seen:
                seen.add(x)
                h = v(x + B, 2)
                prefixes.append(total)
                offset += 1 << total
                heights.append(h)
                total += h
                x = (x + B) >> h
                count['rational_states'] += 1
            assert x == A
            assert total == s
            assert offset == E * A // B
            assert E * A % B == 0
            for q in f:
                assert (offset % q != 0) == (q in good)
                count['cycle_translation_checks'] += 1
            if f.get(3) == 1 and s % 3 != 0:
                assert any(h % 2 == 0 for h in heights)
                count['parity_cycle_checks'] += 1
            count['rational_cycles'] += 1

    # Actual-side-denominator form; these are arithmetic controls, not forests.
    primes = (7, 13, 19, 31, 37, 1093, 3511)
    prime_orders = {q: order(q) for q in primes}
    for size in range(1, 5):
        for selected in combinations(primes, size):
            for b in range(4):
                J = prod(selected)
                B = 3 * 5 ** b * J
                s = lcm(2, 1 if b == 0 else 4 * 5 ** (b - 1),
                        *(prime_orders[q] for q in selected))
                factors = (3,) + (() if b == 0 else (5,)) + selected
                good = [q for q in factors if pow(2, s, B * q) != 1]
                assert (not good) == (pow(2, s, B * prod(factors)) == 1)
                count['side_denominators'] += 1
                if good:
                    continue
                count['stable_side_denominators'] += 1
                assert any(prime_orders[r] % 3 == 0 for r in selected)
                if b:
                    suppliers = [r for r in selected if prime_orders[r] % (5 ** b) == 0]
                    assert suppliers and min(suppliers) >= 6 * 5 ** b + 1
                for q in selected:
                    if pow(2, q - 1, q * q) == 1:
                        continue
                    suppliers = [r for r in selected if r > q and prime_orders[r] % q == 0]
                    assert suppliers and min(suppliers) >= 6 * q + 1
                    count['order_dependency_edges'] += 1
                largest = max(selected)
                assert pow(2, largest - 1, largest * largest) == 1

    log_samples = []
    for J in (7, 19, 31, 7 * 19, 7 * 31):
        for t in range(3, 129):
            sign, z = signed_log(J, t)
            # Avoid materializing an exponential-size integer when |z| is huge.
            if abs(z) < t:
                assert 1 << t <= (J + 1) * 5 ** abs(z)
            else:
                assert 5 > 2  # 5^|z| >= 5^t > 2^t.
            if z >= 0:
                assert (J - sign * pow(5, z, 1 << t)) % (1 << t) == 0
            else:
                assert (J * pow(5, -z, 1 << t) - sign) % (1 << t) == 0
            count['signed_logs'] += 1
            if J == 7 and t in (8, 16, 32, 64, 128):
                log_samples.append(dict(t=t, sign=sign, z=z))

    fixtures = []
    for B in (21, 3279, 10533, 22953, 52665, 263325):
        s = order(B)
        good = [q for q in factor(B) if pow(2, s, B * q) != 1]
        fixtures.append(dict(B=B, order=s, good_primes=good, stable=not good))
    print(json.dumps(dict(status='passed', scope='finite arithmetic regression only',
                          counts=count, fixtures=fixtures,
                          fixed_side_7_signed_logs=log_samples), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
