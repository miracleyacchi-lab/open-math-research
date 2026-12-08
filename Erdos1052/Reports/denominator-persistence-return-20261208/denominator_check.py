#!/usr/bin/env python3
"""Exact arithmetic regression; synthetic states are not H2 witnesses."""
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, lcm, prod
import json
import random

def val(n, p):
    assert n != 0
    n = abs(n)
    z = 0
    while n % p == 0:
        n //= p
        z += 1
    return z

def factor(n):
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

@lru_cache(None)
def prime_order(q):
    assert prime(q) and q > 2
    z = q-1
    for p in factor(z):
        while z % p == 0 and pow(2, z//p, q) == 1:
            z //= p
    assert pow(2, z, q) == 1
    return z

def order(b, sides):
    z = 2
    if b:
        z = lcm(z, 4*5**(b-1))
    for q in sides:
        z = lcm(z, prime_order(q))
    return z

def integer(b, sides):
    return 3*5**b*prod(sides)

def rad(b, sides):
    return 3*(5 if b else 1)*prod(sides)

def stable(b, sides):
    B = integer(b, sides)
    return pow(2, order(b, sides), B*rad(b, sides)) == 1

def U(sides):
    return max((val(prime_order(q), 5) for q in sides), default=0)

def update(A, B, w, new):
    assert 0 < A < B and A % 2 and B % 2 and gcd(A, B) == 1
    assert all(prime(q) and q > 5 and q % 3 == 1 for q in new)
    assert len(new) == len(set(new)) and gcd(prod(new), B) == 1
    h = val(A+B, 2)
    C = (A+B)//2**h
    D = 5**w*prod(new)
    g = gcd(C, D)
    Ap, Bp = C//g, B*D//g
    direct = Fraction(A+B, 2**h*5**w*prod(new)*B)
    assert (direct.numerator, direct.denominator) == (Ap, Bp)
    assert gcd(C, B) == 1 and C < B and Bp % B == 0
    canceled = prod(q for q in new if C % q == 0)
    assert C % canceled == 0 and canceled < B
    b = val(B, 5)
    bp = val(Bp, 5)
    assert bp == (b+w if b else max(0, w-val(C, 5)))
    for q in new:
        assert (Bp % q == 0) == (C % q != 0)
    return Ap, Bp, h, C, bp

rng = random.Random(105220261208)
pool = [7,13,19,31,37,43,61,67,73,79,97,127,151,601,751]
counts = {}
early_cancellations = 0
for _ in range(4000):
    sides = sorted(rng.sample(pool[:9], rng.randrange(3)))
    b = rng.randrange(4)
    B = integer(b, sides)
    A = rng.randrange(1, B, 2)
    while gcd(A, B) != 1:
        A = rng.randrange(1, B, 2)
    new = rng.sample([q for q in pool if q not in sides], rng.randrange(3))
    w = rng.randrange(4)
    Ap, Bp, h, C, bp = update(A, B, w, new)
    early_cancellations += int(b == 0 and w > 0 and bp < w)
    new_sides = sorted(sides + [q for q in new if C % q])
    assert Bp == integer(bp, new_sides)
    L, Lp = order(b, sides), order(bp, new_sides)
    assert Lp % L == 0
    for q in [3] + sides:
        if pow(2, L, q*q) == 1:
            assert pow(2, Lp, q*q) == 1
    if bp:
        assert val(Lp, 5) == max(bp-1, U(new_sides))
        assert (pow(2, Lp, 5**(bp+1)) != 1) == (bp > U(new_sides))
counts['synthetic_update_checks'] = 4000
counts['early_five_cancellation_controls'] = early_cancellations

stable_bases = [(0,[3511]), (1,[3511]), (0,[7,1093])]
certificate_checks = 0
for b, sides in stable_bases:
    assert stable(b, sides)
    B = integer(b, sides)
    for j in range(120):
        A = rng.randrange(1, B, 2)
        while gcd(A, B) != 1:
            A = rng.randrange(1, B, 2)
        new = rng.sample([q for q in pool if q not in sides], j % 3)
        w = j % 4
        Ap, Bp, h, C, bp = update(A, B, w, new)
        retained = [q for q in new if C % q]
        new_sides = sorted(sides + retained)
        Lp = order(bp, new_sides)
        predicted = (bp == 0 or bp <= U(new_sides)) and all(
            pow(2, q-1, q*q) == 1 or Lp % q == 0 for q in retained
        )
        assert predicted == stable(bp, new_sides)
        certificate_checks += 1
counts['stable_transition_certificates'] = certificate_checks

def order_closure(terminal):
    out = set(terminal)
    todo = list(terminal)
    while todo:
        r = todo.pop()
        for q in factor(prime_order(r)):
            if q > 5 and q not in out:
                assert q < r
                out.add(q)
                todo.append(q)
    return sorted(out)

closure_controls = []
for terminal,expected,expected_count in [([1093],[7,13,1093],3),
                                         ([3511],[13,3511],4)]:
    cl = order_closure(terminal)
    assert cl == expected
    other = [q for q in cl if q not in terminal]
    admitted = []
    for mask in range(1 << len(other)):
        sides = terminal + [q for i,q in enumerate(other) if mask >> i & 1]
        for b in range(U(cl)+1):
            if stable(b,sides):
                admitted.append(integer(b,sides))
    assert len(admitted) == expected_count
    closure_controls.append({'terminal':terminal,'closure':cl,
                             'stable_denominators':sorted(admitted)})
counts['fixed_terminal_closure_controls'] = len(closure_controls)
counts['fixed_terminal_stable_denominators'] = sum(
    len(c['stable_denominators']) for c in closure_controls)

# Exact local prime-tree control. It is not a complete binary source.
rows = {
    281921:(1,0,[3,19,2473]),
    2473:(1,0,[1237]),
    1237:(1,0,[619]),
    619:(2,1,[31]),
    31:(5,0,[]),
    19:(2,1,[]),
    3:(2,0,[]),
}
F = Fraction(1)
for p,(h,w,children) in rows.items():
    assert prime(p) and p+1 == 2**h*5**w*prod(children)
    F *= Fraction(p+1,p)
assert F == Fraction(409600,281921) and F < 2
assert (281921-1) % 64 == 0 and 281921 > 2**16+1
A,B = 1,57
states = []
for p,next_p,w,t in [(2473,1237,0,5),(1237,619,0,4),(619,31,1,3)]:
    assert (B*p-A) % 2**t == 0
    Ap,Bp,h,C,bp = update(A,B,w,[])
    assert t > h and (Bp*next_p-Ap) % 2**(t-h) == 0
    assert h+w == 1 or (h+w) % 2 == 1
    states.append([A,B,h,w,C,Ap,Bp])
    A,B = Ap,Bp
assert states[-1] == [43,57,2,1,25,5,57]
counts['local_prime_tree_vertices'] = len(rows)
counts['local_prime_precision_updates'] = len(states)

# Arithmetic five-restoration controls; 601/751 are not admissible side
# forests in the high-dyadic application, and are not claimed to be so.
sequence = [(1,[]),(1,[31]),(2,[31]),(2,[31,601]),
            (3,[31,601]),(3,[31,601,751])]
rest = []
for (b,sides),(bp,new_sides) in zip(sequence,sequence[1:]):
    assert bp >= b and set(sides).issubset(new_sides)
    if b > U(sides) and bp <= U(new_sides):
        added = set(new_sides)-set(sides)
        candidates = [q for q in added if val(prime_order(q),5) >= bp]
        assert candidates
        q = min(candidates)
        assert q >= 6*5**bp+1
        rest.append((bp,q))
assert rest == [(1,31),(2,601),(3,751)]
assert all(rest[j][0] < rest[j+1][0] for j in range(len(rest)-1))
assert len(set(q for b,q in rest)) == len(rest)
assert prod(q for b,q in rest) > 6**len(rest)*5**sum(b for b,q in rest)
counts['synthetic_five_restorations'] = len(rest)

# Actual leaf witness 31 and general finite sanity check of the leaf lemma.
assert prime_order(31) == 5 and 32 > 6*5
leaf_checks = 0
for h in range(2,20):
    for w in range(4):
        q = 2**h*5**w-1
        if q <= 5 or q % 3 != 1 or not prime(q):
            continue
        if prime_order(q) % 5 == 0:
            assert q == 31 and w == 0 and val(prime_order(q),5) == 1
        leaf_checks += 1
counts['small_prime_leaf_controls'] = leaf_checks
print(json.dumps({'status':'PASS','counts':counts,
                  'terminal_closure_controls':closure_controls,
                  'local_cancellation_states':states,
                  'synthetic_restorations':rest,
                  'scope':'Arithmetic regression and one local prime tree; no E/H2 witness.'},
                 indent=2,sort_keys=True))
