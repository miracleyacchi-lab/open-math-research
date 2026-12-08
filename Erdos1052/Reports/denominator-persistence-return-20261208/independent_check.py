"""Independent exact checks of persistence and the sharpened phase bound.

Finite controls only.  Synthetic rational states are not H2 witnesses.
This implementation does not import either collaborator's checker.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod
import json
import re


@lru_cache(None)
def factors(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def prime(n):
    return n > 1 and factors(n) == {n: 1}


def val(n, p):
    assert n > 0
    out = 0
    while n % p == 0:
        n //= p
        out += 1
    return out


@lru_cache(None)
def order2(n):
    assert n > 1 and n % 2
    phi = n
    for q in factors(n):
        phi = phi // q * (q - 1)
    result = phi
    for q in factors(phi):
        while result % q == 0 and pow(2, result // q, n) == 1:
            result //= q
    assert pow(2, result, n) == 1
    assert all(pow(2, result // q, n) != 1 for q in factors(result))
    return result


counts = {"positive_updates": 0, "early_five_cancellations": 0,
          "old_saturated_factor_checks": 0, "five_order_checks": 0,
          "stable_certificate_checks": 0, "prime_ray_prefixes": 0,
          "separation_checks": 0, "terminal_bit_checks": 0,
          "source_cofactor_checks": 0, "supplier_closure_checks": 0,
          "word_checks": 0, "unique_rational_cycles": 0,
          "odd_height_cycles": 0, "word_rotation_checks": 0}

# Exhaustive small positive fractions, rather than randomized path states.
for B in range(3, 102, 2):
    for A in range(1, B, 2):
        if gcd(A, B) != 1:
            continue
        h = val(A + B, 2)
        C = (A + B) >> h
        for w in range(3):
            for q in (1, 7, 13, 19, 31):
                if gcd(q, B) != 1:
                    continue
                D = 5**w * q
                direct = Fraction(A + B, (1 << h) * B * D)
                Ap, Bp = direct.numerator, direct.denominator
                assert Bp % B == 0 and 0 < Ap < Bp
                assert Bp // B == D // gcd(C, D)
                assert gcd(C, B) == 1 and C < B
                b, bp = val(B, 5), val(Bp, 5)
                assert bp == (b + w if b else max(0, w - val(C, 5)))
                if not b and w and bp < w:
                    counts["early_five_cancellations"] += 1
                L, Lp = order2(B), order2(Bp)
                assert Lp % L == 0
                for old, exponent in factors(B).items():
                    if old == 5:
                        continue
                    if pow(2, L, old ** (exponent + 1)) == 1:
                        assert pow(2, Lp, old ** (exponent + 1)) == 1
                        counts["old_saturated_factor_checks"] += 1
                counts["positive_updates"] += 1


def U(J):
    return max((val(order2(q), 5) for q in J), default=0)


def stable(B):
    return pow(2, order2(B), B * prod(factors(B))) == 1


pool = (7, 13, 19, 31, 61, 127, 601, 751)
side_sets = [set(c) for size in range(3) for c in combinations(pool, size)]
for J in side_sets:
    for b in range(1, 5):
        B = 3 * 5**b * prod(J)
        L = order2(B)
        assert val(L, 5) == max(b - 1, U(J))
        assert (pow(2, L, 5**(b + 1)) != 1) == (b > U(J))
        counts["five_order_checks"] += 1

# The exact criterion can be checked on denominator extensions without
# asserting that the extension is produced by an actual prime forest.
for b, old in ((0, {3511}), (1, {3511}), (0, {7, 1093})):
    B = 3 * 5**b * prod(old)
    assert stable(B)
    for new in side_sets:
        if not old.isdisjoint(new):
            continue
        for bp in range(b, b + 4):
            Bp = 3 * 5**bp * prod(old | new)
            Lp = order2(Bp)
            condition = (bp == 0 or bp <= U(old | new)) and all(
                pow(2, q - 1, q*q) == 1 or Lp % q == 0 for q in new
            )
            assert condition == stable(Bp)
            counts["stable_certificate_checks"] += 1

# Supplier closures by independently factored composite orders.
for terminal, expected in ((1093, {7, 13, 1093}), (3511, {13, 3511})):
    closure, queue = {terminal}, [terminal]
    while queue:
        r = queue.pop()
        for q in factors(order2(r)):
            assert q < r
            if q > 5 and q not in closure:
                closure.add(q)
                queue.append(q)
    assert closure == expected
    counts["supplier_closure_checks"] += 1

# Source cofactors are a different construction from positive side
# denominators.  The cofactor test is arithmetic, not E-completion.
for a in range(1, 31):
    source = (1 << a) + 1
    for root, exponent in factors(source).items():
        if root in (2, 5) or exponent != 1:
            continue
        B = source // root
        if B == 1:
            continue
        L = order2(B)
        assert (2 * a) % L == 0
        for q, v in factors(B).items():
            assert pow(2, L, q**v) == 1
            assert pow(2, L, q**(v + 1)) != 1
        if a % 2 == 0:
            assert B % 3 != 0
        counts["source_cofactor_checks"] += 1

# Build genuinely prime finite rays, then check rational separation by
# cross-multiplied exact integers, without binary floating point.
prefixes = []
def extend(seed, p, H, steps):
    prefixes.append((seed, p, H))
    if steps == 0:
        return
    for h in range(1, 5):
        q = (p << h) - 1
        if prime(q):
            extend(seed, q, H + h, steps - 1)

for seed in (3, 5, 7, 11, 13, 31):
    extend(seed, seed, 0, 4)

for seed, q, H in prefixes:
    x = Fraction(q, 1 << H)
    counts["prime_ray_prefixes"] += 1
    for B in range(3, 42, 2):
        low = (x.numerator * B // x.denominator) // 2 * 2
        for A in (low - 2, low, low + 2):
            if A <= 0 or gcd(A, B) != 1:
                continue
            D = B * seed // gcd(A, seed)
            N = order2(D)
            difference = abs(x - Fraction(A, B))
            assert difference.numerator * B * (1 << N) >= difference.denominator
            counts["separation_checks"] += 1
    if 0 < H <= 10:
        modulus = 1 << (H + 1)
        B0 = pow(q, -1, modulus)
        for t in range(2):
            B = B0 + t * modulus
            if B == 1:
                continue
            A = (B * q - 1) >> H
            assert A > 0 and A % 2 == 0 and gcd(A, B) == 1
            assert B * q == (A << H) + 1
            N = order2(B * seed // gcd(A, seed))
            assert H < N
            bits = ((seed * B - A) << H) // B
            assert bits == (seed << H) - q
            counts["terminal_bit_checks"] += 1

# An actual complete local tree checks cancellation before 5 is retained.
rows = {281921: (1, 0, (3, 19, 2473)), 2473: (1, 0, (1237,)),
        1237: (1, 0, (619,)), 619: (2, 1, (31,)),
        31: (5, 0, ()), 19: (2, 1, ()), 3: (2, 0, ())}
incoming = [c for _, _, children in rows.values() for c in children]
assert len(incoming) == len(set(incoming))
assert set(incoming) == set(rows) - {281921}
F = Fraction(1)
for p, (h, w, children) in rows.items():
    assert prime(p) and p + 1 == (1 << h) * 5**w * prod(children)
    F *= Fraction(p + 1, p)
assert F == Fraction(409600, 281921)
assert 281921 > (1 << 16) + 1  # It is NOT the required source root.
state = Fraction(1, 57)
remaining = 5
local = []
for p, next_p, w in ((2473, 1237, 0), (1237, 619, 0), (619, 31, 1)):
    assert (p * state.denominator - state.numerator) % (1 << remaining) == 0
    h = val(p + 1, 2)
    assert remaining > h
    state = (state + 1) / ((1 << h) * 5**w)
    remaining -= h
    assert (next_p * state.denominator - state.numerator) % (1 << remaining) == 0
    local.append([state.numerator, state.denominator])
assert local == [[29, 57], [43, 57], [5, 57]]

# The exact language is inherited from the earlier gap automaton.
# Independent regex and unique-cycle traversal check its new application.
def fibonacci(n):
    x, y = 0, 1
    for _ in range(n):
        x, y = y, x + y
    return x

for width in range(12):
    admissible = 0
    for integer in range(1 << width):
        bits = format(integer, '0%db' % width) if width else ''
        admissible += re.search(r'10(?:00)*1', bits) is None
        counts['word_checks'] += 1
    assert admissible == fibonacci(width + 3) - 1

for B in range(3, 302, 2):
    used = set()
    L = order2(B)
    width = (B - 1).bit_length()
    bound = fibonacci(width + 3) - 1
    for A in range(1, B, 2):
        if gcd(A, B) != 1 or A in used:
            continue
        current, heights = A, []
        while current not in used:
            used.add(current)
            h = val(current + B, 2)
            heights.append(h)
            current = (current + B) >> h
        assert current == A and sum(heights) == L
        code, total = 0, 0
        for h in heights:
            code |= 1 << total
            total += h
        assert code * B == ((1 << L) - 1) * A
        odd_cycle = all(h % 2 for h in heights)
        seen_prefixes = set()
        r = A
        for _ in range(L):
            prefix = (r << width) // B
            assert prefix not in seen_prefixes
            seen_prefixes.add(prefix)
            if odd_cycle:
                assert re.search(r'10(?:00)*1', format(prefix, '0%db' % width)) is None
            r = 2 * r % B
            counts['word_rotation_checks'] += 1
        assert r == A
        if odd_cycle:
            assert L <= bound
            counts['odd_height_cycles'] += 1
        if L > bound:
            assert any(h % 2 == 0 for h in heights)
        counts['unique_rational_cycles'] += 1

print(json.dumps({"status": "PASS", "counts": counts,
                  "local_cancellation_states": local,
                  "scope": "finite exact controls, genuine small prime rays and one local tree; no H2 example or universal proof by enumeration"},
                 indent=2, sort_keys=True))
