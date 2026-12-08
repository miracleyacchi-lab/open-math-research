#!/usr/bin/env python3
"""Exact finite regressions for source-leaf and mod8-budget proof.

No enumeration proves the all-size theorems and no sample is an H2 solution.
Standard library only. Run with: python3 check.py
"""
from collections import Counter
from functools import lru_cache
import json
from math import prod

LIMIT = 320_000
spf = list(range(LIMIT + 1))
spf[0] = spf[1] = 0
for i in range(2, int(LIMIT ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i*i, LIMIT+1, i):
            if spf[j] == j:
                spf[j] = i
primes = [i for i in range(2, LIMIT+1) if spf[i] == i]


def factors(n):
    assert n >= 1
    d = {}
    while n > 1 and n <= LIMIT:
        q = spf[n]
        d[q] = d.get(q, 0) + 1
        n //= q
    if n > 1:
        for q in primes:
            if q*q > n:
                break
            while n % q == 0:
                d[q] = d.get(q, 0) + 1
                n //= q
        if n > 1:
            d[n] = d.get(n, 0) + 1
    return d


def prime(n):
    if n < 2:
        return False
    if n <= LIMIT:
        return spf[n] == n
    for q in primes:
        if q*q > n:
            return True
        if n % q == 0:
            return False
    raise AssertionError('prime sieve too small for deterministic trial certificate')


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def order2(p):
    assert p > 2 and prime(p)
    m = p - 1
    for q in factors(p-1):
        while m % q == 0 and pow(2, m//q, p) == 1:
            m //= q
    assert pow(2, m, p) == 1
    assert all(m % q != 0 or pow(2, m//q, p) != 1 for q in factors(m))
    return m


@lru_cache(None)
def tree(r):
    if r in (2,5) or not prime(r):
        return None
    ff = factors(r+1)
    children = tuple(q for q in ff if q not in (2,5))
    if any(ff[q] != 1 for q in children):
        return None
    vertices = {r}
    height = ff.get(2,0)
    five = ff.get(5,0)
    leaves = {r} if not children else set()
    for q in children:
        child_tree = tree(q)
        if child_tree is None or vertices & child_tree[0]:
            return None
        vv, hh, ww, ll, _ = child_tree
        vertices |= set(vv)
        height += hh
        five += ww
        leaves |= set(ll)
    return frozenset(vertices),height,five,frozenset(leaves),children


counts = Counter()
source_leaf_examples = []
for h in range(1,13):
    for w in range(0,8):
        p = (1 << h) * 5**w - 1
        if not prime(p):
            continue
        counts['prime_smooth_leaves_checked'] += 1
        ord2 = order2(p)
        t = v2(ord2)
        assert t <= 2
        if h >= 3:
            assert t == 0
        elif h == 2:
            assert t == 1
        else:
            assert h == 1 and w >= 2 and w % 2 == 0
            assert pow(5, (p-1)//2, p) == 1
            assert v2(p-1) == 3+v2(w)
        if h == 1:
            source_leaf_examples.append((h,w,p,t))
for w in range(1,22):
    assert v2(5**w-1) == 2+v2(w)
    counts['five_lte_controls']+=1
assert (1,4,1249,2) in source_leaf_examples
assert (1,6,31249,2) in source_leaf_examples
# A true 5-source leaf can exist locally when e is 4 modulo 8:
# ord_{31249}(5)=1736, and 868 is 4 modulo 8. Do not reverse
# the binary-source no-leaf theorem to the five-source.
assert prime(31249)
assert pow(5,1736,31249) == 1
assert all(pow(5,1736//q,31249) != 1 for q in factors(1736))
assert pow(5,868,31249) == 31248 and 868 % 8 == 4
counts['five_source_leaf_asymmetry'] = 1

# Local prime-tree tests. These are NOT configurations satisfying the two sources.
valid_zero_charge_special = []
for p in primes:
    if p < 3 or p > 300_000 or p in (2,5):
        continue
    comp = tree(p)
    if comp is None:
        continue
    counts['genuine_local_roots_checked'] += 1
    v,h,w,leaves,children = comp
    if p % 3 == 2 and p % 16 == 1:
        counts['mod8_supplier_root_controls'] += 1
        assert 3 in children and len(children) >= 2
        assert any(q%4 == 3 for q in children if q != 3)
        assert h >= 5 and len(leaves) >= 2
        if w == 0:
            assert len(children) >= 3
            assert any(q%8 == 5 for q in children if q != 3)
            assert any(q%8 == 7 for q in children if q != 3)
            assert h >= 12 and len(leaves) >= 3
            valid_zero_charge_special.append((p,h,len(leaves),len(v)))
            counts['zero_charge_special_roots'] += 1
assert tree(2417) is not None
assert set(tree(2417)[0]) == {2417,3,13,7,31}
assert tree(2417)[1:4] == (12,0,frozenset({3,7,31}))
assert v2(order2(2417)) == 3
assert pow(2,604,2417) == 2416
assert tree(929) is not None and tree(929)[1] == 8
assert tree(929)[2] == 1 and len(tree(929)[3]) == 2
assert v2(order2(929)) == 4
assert not (17 == 2417) and (2**4+1) == 17
counts['special_concrete_local_controls'] = 2


def divisors(n):
    return [d for d in range(1,n+1) if n%d == 0]


def cyclotomic_odd_plus(x, odd):
    f = {}
    for d in divisors(odd):
        val = x**d + 1
        for f0 in divisors(d):
            if f0 < d:
                assert val % f[f0] == 0
                val //= f[f0]
        assert val > 1
        f[d] = val
    assert prod(f.values()) == x**odd+1
    return f

for k in range(2,6):
    for u in (1,3,5):
        a = (1 << k)*u
        if a > 32:
            continue
        Fs = cyclotomic_odd_plus(1 << (1 << k),u)
        all_factors=[r for val in Fs.values() for r in factors(val)]
        full=1 << a
        assert prod(Fs.values()) == full+1
        if len(all_factors) == len(set(all_factors)) and all(all(vv == 1 for vv in factors(val).values()) for val in Fs.values()):
            assert len(all_factors) >= len(Fs)
            counts['squarefree_binary_packet_samples'] += 1
        counts['binary_packet_replay'] += 1

for s in (1,2):
    for u in (1,3,5,7):
        e = (1<<s)*u
        if e > 12:
            continue
        Fs=cyclotomic_odd_plus(5**(1<<s),u)
        assert Fs[1] % 2 == 0 and (Fs[1]//2)>1
        assert all(v%2==1 for d,v in Fs.items() if d>1)
        ff=[r for d,val in Fs.items() for r in factors(val//2 if d==1 else val) if r not in (2,5)]
        if len(ff) == len(set(ff)) and all(all(e2 == 1 for e2 in factors(val//2 if d==1 else val).values()) for d,val in Fs.items()):
            assert len(ff) >= len(Fs)
            counts['squarefree_five_packet_samples'] += 1
        counts['five_packet_replay'] += 1

for u in range(1,250,2):
    omega=sum(factors(u).values())
    tau=len(divisors(u))
    assert tau >= omega+1
    counts['tau_omega_controls'] += 1

print(json.dumps(dict(status='PASS',counts=dict(sorted(counts.items())),
                      zero_charge_roots=valid_zero_charge_special[:20],
                      smooth_binary_leaf_examples=source_leaf_examples[:15],
                      scope='finite arithmetic checks and local genuine plus trees; no full-E/H2 witnesses'),indent=2))
