"""Integer replays for ANCHOR_ORDER, TWO_STEP_CUT, STEWART_CUTOFF and SINGLE_WORD."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd, lcm, prod

from verify_order_mass import KNOWN, divisors, factor


def subsets(items, minimum=0):
    items = tuple(items)
    for size in range(minimum, len(items) + 1):
        yield from combinations(items, size)


def val(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


@cache
def order(p, q):
    assert gcd(p, q) == 1 and factor(q) == {q: 1}
    return next(d for d in divisors(q - 1) if pow(p, d, q) == 1)


def regular(p, t):
    half = (p + 1) // 2
    return t == 1 and half % 2 == 1 and factor(half) == {half: 1}


def runs(rows):
    run_for = {}
    all_runs = {}
    for p in sorted(set(rows) - {2}):
        z = run_for[(p + 1) // 2] if regular(p, rows[p]) else p
        run_for[p] = z
        all_runs.setdefault(z, []).append(p)
    for z, labels in all_runs.items():
        assert labels == [1 + 2**j * (z - 1) for j in range(len(labels))]
        assert len(labels) - 1 < order(2, z)
    return run_for, all_runs


def anchor_tests(rows):
    run_for, all_runs = runs(rows)
    packets = {}
    for p, t in rows.items():
        if p != 2 and t == 1:
            continue
        for b in divisors(t):
            if t // b % 2 == 0:
                continue
            witnesses = {q for q in factor(p**t + 1) if q > 2 and order(p, q) == 2*b}
            if not witnesses:
                assert (p, b) == (2, 3) or (b == 1 and set(factor(p+1)) == {2})
                continue
            for q in witnesses:
                z = run_for[q]
                for r in factor(b):
                    if r != 2:
                        assert all(v % r == 1 and (v**rows[v]+1) % r != 0
                                   for v in all_runs[z])
            packets[p, b] = witnesses

    five_support = {p for p, t in rows.items() if p > 2 and t > 1} == {5}
    tests = 0
    for selected in subsets(packets):
        candidates = {z for z, labels in all_runs.items()
                      if any((labels[-1]-1) % (2*b) == 0 for _, b in selected)}
        assert sum(rows[z] for z in candidates) >= len(selected)
        if five_support:
            # Real witness matching is stronger than just testing the candidate count.
            choices = [{run_for[q] for q in packets[key]} for key in selected]

            def matches(i, used):
                return (i == len(choices) or
                        any(matches(i+1, used | {z}) for z in choices[i] - used))

            assert len(candidates) >= len(selected) and matches(0, set())
        tests += 1

    if five_support:
        a, e = rows[2], rows[5]
        odds = tuple(t >> val(t, 2) for t in (a, e))
        for d in set(divisors(odds[0])) | set(divisors(odds[1])):
            if d == 1:
                continue
            count = sum(len(divisors(u//d)) for u in odds if u % d == 0)
            eta = int(d == 3 and a % 6 == 3)
            assert sum(z % (2*d) == 1 for z in all_runs) >= count - eta
    return tests, len(all_runs)


# A large synthetic three-index row. Check both primality and exact multiplicity.
F105 = {3: 2, 11: 1, 43: 1, 211: 1, 281: 1, 331: 1,
        5419: 1, 86171: 1, 664441: 1, 1564921: 1}


def cut(b, t, indices, prime_factors):
    row = b**t + 1
    prime_powers = {r: r**val(t, r) for r in indices}
    assert all(t % r == 0 and r % 2 and factor(r) == {r: 1} for r in indices)
    lower = {r: b**(t//v) + 1 for r, v in prime_powers.items()}
    k, rem = divmod(row, lcm(*lower.values()))
    assert rem == 0 and k % 2 == 1
    exact, main_degree, error_cap = Fraction(1), 0, Fraction(0)
    for subset in subsets(indices):
        u = t // prod(prime_powers[r] for r in subset)
        if subset:
            assert gcd(*(lower[r] for r in subset)) == b**u + 1
        sign = (-1)**len(subset)
        exact *= Fraction(b**u + 1)**sign
        main_degree += sign*u
        error_cap += Fraction(1, b**u)
    assert exact == k and error_cap < Fraction(1, b-1)
    assert main_degree == t*prod(Fraction(v-1, v) for v in prime_powers.values())
    coprime_part = k // prod(r**val(k, r) for r in indices)
    modulus = 2**(val(t, 2)+1) * prod(indices)
    for q, exponent in prime_factors.items():
        if q == 2:
            continue
        period = order(b, q)
        assert period % 2 == 0 and t % (period//2) == 0 and (2*t//period) % 2
        for r in indices:
            if (q-1) % r:
                assert lower[r] % q == 0
                assert exponent - val(lower[r], q) == val(prime_powers[r], q)
        if k % q == 0:
            assert all(q == r or q % r == 1 for r in indices)
            assert all(gcd(q**s+1, prod(indices)) == 1 for s in range(1, 8))
        if coprime_part % q == 0:
            assert q % modulus == 1
    assert all(val(k, r) <= val(t, r) for r in indices)
    return coprime_part


def solution_cuts(rows):
    by_indices = {}
    for b, t in rows.items():
        facts = factor(b**t + 1)
        for r in (3, 5, 7, 11, 13, b):
            if r == 2:
                continue
            u = t // r**val(t, r)
            children = [q for q in facts if q > 2 and rows[q] == 1 and (q+1) % r == 0]
            assert all((b**u+1) % q == 0 for q in children)
            received = sum(val(q+1, r) for q in children)
            assert r**received <= b**u+1
            if r == b:
                assert received <= u-1
        for j in subsets(sorted(set(factor(t)) - {2}), 1):
            by_indices.setdefault(j, []).append(cut(b, t, j, facts))
    count = 0
    for j, parts in by_indices.items():
        capacity = prod(q**e for q, e in rows.items() if q % prod(j) == 1)
        for subfamily in subsets(parts, 1):
            assert capacity % prod(subfamily) == 0
            count += 1
    return count


def sparse_control(rows):
    primes = sorted(rows)
    p_max, t_max = primes[-1], max(rows.values())
    dyadic = sum(val(p**t+1, 2) for p, t in rows.items() if p != 2)
    assert dyadic == rows[2]+1 and len(rows) <= rows[2]+2 <= t_max+2
    max_gap = max(v-u for u, v in zip(primes, primes[1:]))
    assert max_gap*(len(primes)-1) >= p_max-2
    for p, t in rows.items():
        if t > 1 and (p, t) != (2, 3):
            witnesses = [q for q in factor(p**t+1) if q > 2 and order(p, q) == 2*t]
            assert witnesses and all(q in rows and 2*t+1 <= q <= p_max for q in witnesses)
    return p_max, t_max, max_gap


def word_controls():
    rows = factor(KNOWN[-1])
    assert factor(2**rows[2]+1) == {5: 1, 13: 1, 37: 1, 109: 1}
    assert factor(5**rows[5]+1) == {2: 1, 313: 1}
    assert sum(val(p**t+1, 2) for p, t in rows.items() if p != 2) == 19
    assert sum(val(p**t+1, 5) for p, t in rows.items() if p != 5) == 4
    # P and Q with an empty unary word at each of the specified roots.
    m, u = 1, 0
    a, d = 2**18, 5**4
    assert 5*13*109*(37*m-u) == 1+a and 2*(313*m-u) == 1+d
    f1, f0 = -5*13*109, 5*13*109*37-1-a
    g1, g0 = -2, 2*313-1-d
    assert f1*g0-f0*g1 == 0

    # The same unknown word occurs above a fixed fork and its two children
    # on the binary side, and above the single fixed five-side root.
    x, y, field = 2, 5, 101
    m = x*y
    f = lambda u: m*(2*(7*m-u)*(19*m-u)-1)-u-1-2**11*x**4
    g = lambda u: 2*(31*m-u)-1-5*y**4
    a2, a0 = (f(2)-2*f(1)+f(0))//2, f(0)
    a1, g1, g0 = f(1)-a2-a0, g(1)-g(0), g(0)
    resultant = (a2*g0*g0-a1*g1*g0+a0*g1*g1) % field
    root = -g0*pow(g1, -1, field) % field
    assert root == 60 and resultant == (g1*g1*f(root)) % field == 15
    assert all(f(u) % field or g(u) % field for u in range(field))
    return resultant


if __name__ == '__main__':
    for n, known_m in zip(KNOWN, (1, 1, 1, 2, 7)):
        rows = factor(n)
        assert prod(p**t+1 for p, t in rows.items()) == 2*n
        subsets_checked, m = anchor_tests(rows)
        assert m == known_m
        p, t, gap = sparse_control(rows)
        print(f'{n}: P={p} T={t} a={rows[2]} omega={len(rows)} m={m} '
              f'max_gap={gap} anchor_subsets={subsets_checked} aggregate_cuts={solution_cuts(rows)}')
    count = 0
    for b, t in ((2, 15), (3, 15), (3, 21), (5, 15), (2, 45), (2, 105)):
        facts = F105 if (b, t) == (2, 105) else factor(b**t + 1)
        assert all(factor(q) == {q: 1} for q in facts)
        assert prod(q**e for q, e in facts.items()) == b**t + 1
        for j in subsets(sorted(set(factor(t)) - {2}), 1):
            cut(b, t, j, facts)
            count += 1
    print(f'{count} synthetic exact cuts, including all seven nonempty subsets at t=105')
    print(f'Wall empty-word resultant 0; nested-fork resultant modulo 101 = {word_controls()}')
    print('Asymptotic constants and thresholds are not evaluated by these finite controls.')
