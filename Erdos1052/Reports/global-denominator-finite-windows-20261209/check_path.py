#!/usr/bin/env python3
"""Finite controls for PROOF.md; no full-E enumeration."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd
import hashlib
import json
from pathlib import Path


def valuation(n, q):
    assert n > 0
    v = 0
    while n % q == 0:
        v += 1
        n //= q
    return v


@lru_cache(None)
def factors(n):
    out = {}
    q = 2
    while q * q <= n:
        if n % q == 0:
            out[q] = valuation(n, q)
            n //= q ** out[q]
        q = 3 if q == 2 else q + 2
    if n > 1:
        out[n] = 1
    return out


def is_prime(n):
    return n >= 2 and factors(n) == {n: 1}


@lru_cache(None)
def tree(p):
    """Return genuine complete unique-supply local tree, or None."""
    assert is_prime(p) and p not in (2, 5)
    fac = factors(p + 1)
    children = tuple(q for q in fac if q not in (2, 5))
    if any(fac[q] != 1 for q in children):
        return None
    used = {p}
    for q in children:
        below = tree(q)
        if below is None or used.intersection(below[0]):
            return None
        used.update(below[0])
    return frozenset(used), children


def paths(p):
    children = tree(p)[1]
    if not children:
        yield (p, 1)
    for q in children:
        for tail in paths(q):
            yield (p,) + tail


@lru_cache(None)
def order2(b):
    assert b > 1 and b % 2
    phi = b
    for q in factors(b):
        phi = phi // q * (q - 1)
    order = phi
    for q in factors(phi):
        while order % q == 0 and pow(2, order // q, b) == 1:
            order //= q
    assert pow(2, order, b) == 1
    return order


counts = Counter()
controls = []


def check_path(path, keep=False):
    ell = len(path) - 1
    x = [Fraction(1)]
    multipliers = []
    rows = []
    total = 1
    r = path[0]
    side_seen = set()
    boundary_states = 0
    for i, (p, nxt) in enumerate(zip(path, path[1:])):
        assert is_prime(p) and p not in (2, 5)
        assert nxt == 1 or (is_prime(nxt) and p > nxt)
        assert (p + 1) % nxt == 0
        m = (p + 1) // nxt
        h, w = valuation(m, 2), valuation(m, 5)
        assert h >= 1
        j = m // (2 ** h * 5 ** w)
        sides = set(factors(j))
        assert all(factors(j)[q] == 1 for q in sides)
        assert not sides.intersection(side_seen)
        assert not sides.intersection(path)
        side_seen.update(sides)
        before = x[-1]
        after = (before + 1) / m
        total *= m
        assert 0 < after <= 1
        assert Fraction(nxt) - after == Fraction(r - 1, total)
        assert after.denominator == total // gcd(r - 1, total)
        assert after.denominator % before.denominator == 0
        v = valuation(r - 1, 2)
        hh = valuation(total, 2)
        if hh < v:
            assert after.numerator % 2 == after.denominator % 2 == 1
        elif hh == v:
            assert after.numerator % 2 == 0 and after.denominator % 2 == 1
        else:
            assert after.numerator % 2 == 1 and after.denominator % 2 == 0
        boundary_states += int(after.numerator % 2 == 0)
        pure = not w and j == 1
        change = after.denominator > before.denominator
        boundary = (pure and not change and before.numerator % 2 == 1
                    and after.numerator % 2 == 0)
        marked = not pure or change or boundary
        rows.append((h, w, j, marked, change, boundary))
        multipliers.append(m)
        x.append(after)
    assert boundary_states <= 1
    n = x[-1].denominator
    assert n >= 2
    assert all(m <= 2 * n for m in multipliers)
    assert path[-2] <= 2 * n - 1
    assert all(t.denominator <= n for t in x)
    k = sum(row[1] for row in rows)
    d = n.bit_length() - 1
    assert sum(row[4] for row in rows) <= d
    assert sum(row[5] for row in rows) <= 1
    # Stronger than the theorem's pi(2N) overcount: actual side-label count.
    mark_bound = k + len(side_seen) + d + 1
    assert sum(row[3] for row in rows[:-1]) <= mark_bound
    # The terminal row is EXPLICITLY excluded, whether marked or not.
    i = 0
    while i < ell - 1:
        if rows[i][3]:
            i += 1
            continue
        start = i
        while i < ell - 1 and not rows[i][3]:
            i += 1
        b = x[start].denominator
        assert all(xx.denominator == b and xx.numerator % 2 == 1
                   for xx in x[start:i + 1])
        assert b % 2
        for row_index in range(start, i):
            a = x[row_index].numerator
            assert rows[row_index][0] == valuation(a + b, 2)
        period = order2(b) if b > 1 else 1
        bottom = path[i]
        height = sum(row[0] for row in rows[start:i])
        assert is_prime(bottom)
        assert height < bottom * period <= bottom * n
        assert path[start] < bottom * (1 << height)
        counts['regular_blocks'] += 1
        counts['regular_height'] += height
    counts['paths'] += 1
    counts['rows'] += ell
    counts['unmarked_leaf_rows'] += int(not rows[-1][3])
    counts['even_terminal_denominators'] += int(n % 2 == 0)
    counts['odd_terminal_denominators'] += int(n % 2 == 1)
    counts['even_numerator_boundary_states'] += boundary_states
    if keep:
        controls.append({'path': path,
                         'fractions': [str(q) for q in x],
                         'multipliers': multipliers,
                         'terminal_denominator': n,
                         'five_charge': k,
                         'leaf_row_marked': rows[-1][3]})


limit = 10000
for root in range(3, limit + 1, 2):
    if root == 5 or not is_prime(root):
        continue
    full = tree(root)
    if full is None:
        continue
    counts['genuine_local_roots'] += 1
    for path in paths(root):
        check_path(path, keep=(path == (2113, 7, 1)))

assert tree(281921) is not None
for path in paths(281921):
    check_path(path, keep=(path == (281921, 2473, 1237, 619, 31, 1)))

# Independent direct cycle controls. Compute cycles by the rational rule,
# and compare the accumulated height with an independently factored order.
for b in range(3, 102, 2):
    for a in range(1, b, 2):
        if gcd(a, b) != 1:
            continue
        aa = a
        total_h = 0
        seen = set()
        while aa not in seen:
            seen.add(aa)
            h = valuation(aa + b, 2)
            aa = (aa + b) // (1 << h)
            total_h += h
        assert aa == a and total_h == order2(b)
        scale = 1 << total_h
        assert (scale - 1) * a % b == 0
        c = (scale - 1) * a // b
        for p in (3, 7, 11, 13, 19, 31):
            residue = 0
            for step in range(1, p + 1):
                residue = (scale * residue - c) % p
                if residue == 0:
                    break
            else:
                raise AssertionError('No affine return within p iterations')
            counts['affine_return_controls'] += 1
        counts['rational_cycle_controls'] += 1

for p in (3, 7, 11, 13, 19, 31):
    residue = 0
    for step in range(1, p + 1):
        residue = (2 * residue - 1) % p
        if residue == 0:
            break
    else:
        raise AssertionError('B=1 affine return failed')
    counts['unit_phase_controls'] += 1

# Elementary inherited direct-source c<=2 collision certificate.
assert pow(2, 50, 41) == 40 and pow(2, 50, 101) == 100
assert (41 + 1) % 3 == (101 + 1) % 3 == 0

assert any(c['path'] == (2113, 7, 1) and not c['leaf_row_marked']
           for c in controls)
assert counts['odd_terminal_denominators'] > 0
assert counts['even_terminal_denominators'] > 0
assert counts['even_numerator_boundary_states'] > 0
result = {'status': 'all assertions passed',
          'scope': 'finite genuine local prime trees and arithmetic controls; '
                   'no claim of source-balanced E witnesses',
          'enumeration_root_limit': limit,
          'counts': dict(sorted(counts.items())),
          'selected_controls': controls,
          'proof_sha256': hashlib.sha256(Path(__file__).with_name(
              'PROOF.md').read_bytes()).hexdigest()}
print(json.dumps(result, indent=2))
