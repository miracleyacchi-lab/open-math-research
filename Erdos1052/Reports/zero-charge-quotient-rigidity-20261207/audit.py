#!/usr/bin/env python3
"""Exact regressions for local quotient rigidity; not a finite search proof.

Only the Python standard library is used. All factorizations are complete trial
division; no probable-prime input is accepted. Large packet identities below
are arithmetic identities, not factorizations of their integer values.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import permutations
from math import isqrt, prod
from pathlib import Path
import json
import platform


counts = Counter()


@cache
def factor(n):
    assert n >= 1
    original, out, d = n, {}, 2
    while d*d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out[d] = e
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] = 1
    assert prod(p**e for p, e in out.items()) == original
    return tuple(out.items())


def fac(n):
    return dict(factor(n))


def prime(n):
    return n >= 2 and factor(n) == ((n, 1),)


def divisors(n):
    ds = [1]
    for p, e in factor(n):
        ds = [d*p**j for d in ds for j in range(e+1)]
    return sorted(ds)


def omega(n):
    return sum(fac(n).values())


def oddpart(n):
    while n % 2 == 0:
        n //= 2
    return n


def U(p):
    return F(p+1, p-1)


@cache
def envelope(p):
    if p >= 10000:
        return U(p)
    counts["envelope_states"] += 1
    lower = 2*p*(p+2)-1
    choices = [F(1), U(lower)]
    q = 2*p-1
    while q < lower and q < 10000:
        counts["envelope_unary_candidates"] += 1
        if q != 5:
            counts["envelope_trial_primality_checks"] += 1
            if prime(q):
                choices.append(envelope(q))
        q = 2*(q+1)-1
    if q < lower:
        choices.append(U(q))
    return F(p+1, p)*max(choices)


@cache
def closure(T):
    assert T % 2 == 1
    sf = fac(T)
    supplies = Counter({p: e for p, e in sf.items() if p not in (2, 5)})
    todo, rows = list(supplies), {}
    while todo:
        p = todo.pop()
        if p in rows:
            continue
        row = fac(p+1)
        rows[p] = row
        for q, e in row.items():
            if q not in (2, 5):
                assert q < p
                supplies[q] += e
                todo.append(q)
    legal = all(e == 1 for e in supplies.values())
    H = sum(row.get(2, 0) for row in rows.values())
    W = sf.get(5, 0) + sum(row.get(5, 0) for row in rows.values())
    abundant = prod((F(p+1, p) for p in rows), start=F(1))
    if legal:
        assert T*abundant == 2**H*5**W
    return {
        "T": T, "legal": legal, "vertices": sorted(rows),
        "H": H, "W": W, "F": abundant,
        "oversupply": {p: e for p, e in supplies.items() if e > 1},
    }


def Q(m, t):
    q, r = divmod(2**(m*t)+1, 2**m+1)
    assert r == 0 and t % 2 == 1
    return q


def pure_allowed(m, t):
    """Necessary conditions only; does not assert existence or primality of leaves."""
    if not prime(t):
        return False
    if m == 1:
        return t in (3, 5, 7)
    if m == 2:
        return t == 3
    u = oddpart(m)
    k = (m//u).bit_length()-1
    fs = fac(u)
    if k < 2 or len(fs) != 1 or t not in fs or t < 5:
        return False
    j = fs[t]
    if k % 2:
        return j % 2 == 1 and t % 3 == 2
    if t == 5:
        return j % 2 == 0
    return j % 2 == 1 and t % 3 == 1 and t % 5 in (2, 3)


def orders(t):
    primes = [p for p, e in factor(t) for _ in range(e)]
    return sorted(set(permutations(primes)))


caps = {p: envelope(p) for p in (3, 7, 31, 127, 8191)}
assert caps == {
    3: F(1440, 967), 7: F(8192, 6583), 31: F(8192, 7791),
    127: F(8192, 8127), 8191: F(4096, 4095),
}
C = prod(caps.values(), start=F(1))*F(49152, 49151)
assert C == F(1180591620717411303424, 600933325557896522919) < 2
U0 = F(45760, 36771)*F(256, 243)*F(64, 63)*F(3072, 3071)
assert U0 == F(767725404160, 576249850323) < F(4, 3)
assert C < F(512, 257)
b4cap = caps[31]*caps[127]*caps[8191]*F(49152, 49151)
assert b4cap == F(4503599627370496, 4248038789094555) < F(256, 241)
counts["core_constant_checks"] = 9

for m in range(6, 102, 2):
    x = F(1, 2**m)
    assert (1-5*x/8)*(1-x/3) - (1-x+2*x*x) == x*(1-43*x)/24 > 0
    for t in range(3, 32, 2):
        exact = (1+x)/(1+x**t)
        assert exact >= 1/(1-x+x*x) > 1/((1-5*x/8)*(1-x/3))
        assert exact > 1/(1-x/3)
        counts["first_parent_and_leaf_gap_profiles"] += 1


@cache
def packet(b, d):
    assert d % 2 == 1
    n = 2**(b*d)+1
    for v in divisors(d):
        if v < d:
            q, r = divmod(n, packet(b, v))
            assert r == 0
            n = q
    return n


def phi(d):
    ans = d
    for p in fac(d):
        ans = ans//p*(p-1)
    return ans


def selected(d):
    fs = fac(d)
    return len(fs) % 2 == 0 or all(e == 1 for e in fs.values())


def potential(u):
    js = list(fac(u).values())
    even = (prod(1+j for j in js)+prod(1-j for j in js))//2
    return even + (2**(len(js)-1) if js else 0)


for b in (4, 8, 16):
    for d in range(1, 64, 2):
        fs = fac(d)
        rad = prod(fs)
        z = b*d//rad
        x = F(1, 2**z)
        value = F(packet(b, d), 2**(b*phi(d)))
        eps = (-1)**len(fs)
        mobius = F(1)
        for j in divisors(rad):
            sign = (-1)**len(fac(rad//j))
            mobius *= (1+x**j)**sign
        assert value == mobius
        if eps == 1:
            assert 1 < value <= 1+x
            if b >= 8:
                assert 2/value >= F(512, 257) > C
        elif b >= 8:
            assert 1-x < value < 1-x+2*x*x < 1
        counts["exact_packet_normalizations"] += 1

for u in range(1, 501, 2):
    assert potential(u) == sum(selected(d) for d in divisors(u))
    counts["potential_divisor_counts"] += 1
for u in range(1, 50, 2):
    for t in range(3, 22, 2):
        v = u*t
        old = set(divisors(u))
        expected = sum(selected(d) for d in divisors(v) if d not in old)
        assert potential(v)-potential(u) == expected
        counts["relative_potential_counts"] += 1

# These are deliberately relaxed arithmetic orderings. Marking an increment as
# allowed to have zero cost does NOT construct an admissible prime forest.
for m in range(1, 129):
    for t in range(3, 128, 2):
        r = omega(t)
        min_costs = []
        for order in orders(t):
            base, bits = m, []
            for q in order:
                bits.append(0 if pure_allowed(base, q) else 1)
                base *= q
            assert not any(bits[i] == bits[i+1] == 0 for i in range(len(bits)-1))
            c = sum(bits)
            assert r <= 2*c+1
            min_costs.append(c)
            counts["abstract_prime_factor_orderings"] += 1
        best = max(min_costs)
        u = oddpart(m)
        if m in (1, 2):
            assert r <= best+1
        if (m >= 3 and m % 2) or (m >= 6 and m % 4 == 2):
            assert r <= best
        if m % 4 == 0 and len(fac(oddpart(m*t))) >= 2:
            assert r <= best
        if m >= 4 and u == 1:
            assert r <= 2*best
        counts["abstract_budget_profiles"] += 1

actual = []
pure_cases = []
for m in range(1, 15):
    for t in range(3, 43//m+1, 2):
        if m*t > 42:
            continue
        T = Q(m, t)
        c = closure(T)
        counts["fully_factored_actual_quotients"] += 1
        row = {"m": m, "t": t, "T": T, "legal": c["legal"]}
        if c["legal"]:
            W, r = c["W"], omega(t)
            row.update(H=c["H"], W=W, vertices=c["vertices"])
            assert r <= 2*W+1
            if m in (1, 2):
                assert r <= W+1
            if (m >= 3 and m % 2) or (m >= 6 and m % 4 == 2):
                assert r <= W
            if m % 4 == 0 and len(fac(oddpart(m*t))) >= 2:
                assert r <= W
            if m >= 4 and oddpart(m) == 1:
                assert r <= 2*W
            if W == 0:
                assert pure_allowed(m, t)
                assert c["H"] == m*(t-1)
                assert c["F"] == F(1+F(1, 2**m), 1+F(1, 2**(m*t)))
                pure_cases.append([m, t])
            for order in orders(t):
                base, total_W, seen = m, 0, set()
                for q in order:
                    cc = closure(Q(base, q))
                    assert cc["legal"]
                    assert not seen.intersection(cc["vertices"])
                    seen.update(cc["vertices"])
                    total_W += cc["W"]
                    base *= q
                assert total_W == W and seen == set(c["vertices"])
                counts["actual_disjoint_additive_orderings"] += 1
            counts["admissible_actual_quotients"] += 1
            if c["F"] >= 2:
                counts["actual_quotients_with_abundance_at_least_two"] += 1
        else:
            row["oversupply"] = c["oversupply"]
        actual.append(row)
assert pure_cases == [[1, 3], [1, 5], [1, 7], [2, 3]]

relaxed = closure(43*103*37*31)
assert relaxed["legal"] and relaxed["W"] > 0 and relaxed["F"] > 2
counts["nonquotient_admissible_forest_above_two"] += 1
empty = closure(25)
assert empty["legal"] and empty["vertices"] == [] and empty["W"] == 2
counts["empty_forest_positive_charge"] += 1

sources = []
for a in range(1, 43):
    c = closure(2**a+1)
    counts["fully_factored_binary_sources"] += 1
    if not c["legal"]:
        continue
    u = oddpart(a)
    b, X = a//u, c["W"]
    cb = closure(2**b+1)
    assert cb["legal"]
    qq = closure(Q(b, u))
    assert qq["legal"] and qq["W"] == X-cb["W"]
    assert not set(cb["vertices"]).intersection(qq["vertices"])
    if b == 2:
        assert cb["W"] == 1 and omega(u) <= X
        if any(q != 3 for q in fac(u)):
            assert omega(u) <= X-1
    elif b >= 4:
        assert cb["W"] >= 1
        assert omega(u) <= 2*(X-cb["W"]) <= 2*X-2
        if len(fac(u)) >= 2:
            assert omega(u) <= X-cb["W"] <= X-1
        counts["admissible_high_dyadic_source_controls"] += 1
    sources.append({"a": a, "b": b, "u": u, "X": X, "X_b": cb["W"]})
    counts["admissible_binary_sources"] += 1

for t in (3, 5, 7):
    assert closure(Q(1, t))["legal"]
    assert not closure(2**t+1)["legal"]
    counts["quotient_versus_full_source_controls"] += 1

known = []
for a, e, expected in (
    (2, 1, 60), (6, 1, 87360), (18, 4, 146361946186458562560000)
):
    c2 = closure(2**a+1)
    T5 = 5**e+1
    while T5 % 2 == 0:
        T5 //= 2
    c5 = closure(T5)
    assert c2["legal"] and c5["legal"]
    assert not set(c2["vertices"]).intersection(c5["vertices"])
    ps = c2["vertices"]+c5["vertices"]
    N = 2**a*5**e*prod(ps)
    assert N == expected
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in ps) == 2*N
    known.append({"a": a, "e": e, "N": N, "X": c2["W"]})
    counts["known_E_controls_outside_H2"] += 1


def serial(x):
    if isinstance(x, F):
        return {"numerator": x.numerator, "denominator": x.denominator}
    raise TypeError(type(x).__name__)


report = {
    "status": "PASS",
    "python": platform.python_version(),
    "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    "counts": dict(sorted(counts.items())),
    "pure_path_envelopes": caps,
    "pure_forest_cap": C,
    "b4_cap": b4cap,
    "pure_actual_quotients": pure_cases,
    "actual_quotients": actual,
    "admissible_binary_sources": sources,
    "known_E_controls": known,
    "scope": [
        "All finite factorizations use complete integer trial division.",
        "Abstract orderings are relaxed patterns, not solutions or prime forests.",
        "Packet normalization checks are exact identities, not full factorization of large packets.",
        "No finite search limit is a hypothesis of the mathematical theorems.",
        "No Lean, official acceptance, global a/e/X cap, or H2 solution claim.",
    ],
}
print(json.dumps(report, default=serial, ensure_ascii=False, indent=2, sort_keys=True))
