"""Exact small layers and checks on identities. Python >=3.9. No external packages."""
from fractions import Fraction as F
from math import prod
from collections import Counter
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Assertions are required")


@lru_cache(None)
def factors(n):
    assert n >= 1
    ret = {}
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            ret[p] = e
        p = 3 if p == 2 else p + 2
    if n > 1:
        ret[n] = 1
    return ret


def v2(n):
    return (n & -n).bit_length() - 1


def omega(n):
    return sum(factors(n).values())


def free(x):
    return (x+1) % 4 == 2 and omega((x+1)//2) == 1


# Enumerate all solutions with fixed a by adding full odd components x in
# increasing order. A partial product P<2 with at most k remaining components
# needs P(1+1/x)^k >= 2. Powers and all comparisons are exact integers.
def small(a):
    answers = []
    count = Counter()
    def dfs(xs, bases, weight, remaining):
        count["nodes"] += 1
        if weight == 2:
            if remaining == 0:
                answers.append((2**a)*prod(xs))
            return
        if weight > 2 or remaining <= 0:
            return
        x = xs[-1]+2 if xs else 3
        while weight.numerator*(x+1)**remaining >= 2*weight.denominator*x**remaining:
            count["tested"] += 1
            fs = factors(x)
            if len(fs) == 1 and (p := next(iter(fs))) not in bases:
                dfs(xs+[x], bases | {p}, weight*F(x+1, x), remaining-v2(x+1))
            x += 2
    dfs([], set(), F(2**a+1, 2**a), a+1)
    print("a", a, "nodes", count["nodes"], "tested", count["tested"], "solutions", answers)
    return answers


def check(n):
    fs = factors(n)
    a = fs[2]
    Y = 2**a+1
    rows = {p:p**e for p,e in fs.items() if p != 2}
    xs = set(rows.values())
    assert Y*prod(x+1 for x in xs) == 2*n
    D = sum(not free(x) for x in xs)
    B2 = sum(p%8 == 7 and fs[p] > 1 for p in rows)
    K = omega(n)-2*len(fs)+3
    W = sum(omega(x+1)-2 for x in xs)
    U = sum(fs[p]-1 for p in rows)
    V = a+1-len(rows)
    assert K == U+V == omega(Y)+W and D <= W+1 and B2 <= 2*W
    arcs = {p:(x+1)//2 for p,x in rows.items() if free(x)}
    assert len(arcs) == len(set(arcs.values())) and set(arcs.values()) <= rows.keys()
    assert Y*prod((x+1)>>v2(x+1) for x in xs if not free(x)) == (
        prod(p**(fs[p]-1) for p in rows)*prod(rows.keys()-set(arcs.values())))
    levels = (a-1).bit_length()
    assert len(factors(Y)) <= D*(2+levels)+1
    assert sum(q%15 != 1 for q in factors(Y)) <= 2*D+2
    tails = [x for x in xs if 2*x-1 not in xs]
    b = len(tails)
    f = [next(iter(factors(x).values())) for x in tails]
    t = sum(e >= 2 for e in f)
    weight = 2**(b-t)*prod(f)
    assert weight <= 2**(2*K-1) and weight**2 <= 36*2**(4*U+V)
    assert n.bit_length() <= (4*K*4**K)*(4*K*4**K+2)+1
    print("n", n, "D", D, "B2", B2, "K", K, "W", W, "U", U, "V", V, "b", b)
    return D,W


assert sorted(n for a in range(1,7) for n in small(a)) == [6,60,90,87360]
assert [check(n) for n in (6,60,90,87360)] == [(1,0),(1,0),(0,0),(2,1)]
assert check(146361946186458562560000)[0] == 6

assert F(192,191)*F(128,65)*F(129,128) == F(24768,12415) < 2
assert max(F(15,13),F(12,11),F(122,121)*F(10,9),F(21,20)*F(10,9),
           F(49,48)*F(98,97),F(170,169)*F(14,13),F(14,13)*F(2402,2401)*F(50,49)) < F(6,5)
assert {2**j%11 for j in range(1,11)} == set(range(1,11))
A = [1,-1,1]
B = [1,1,0,-1,-1,-1,0,1,1]
assert [sum(x*y for i,x in enumerate(A) for j,y in enumerate(B) if i+j == k)
        for k in range(11)] == [1,0,0,0,0,-1,0,0,0,0,1]

# Independent finite checks of the block identity and reciprocal cocycle.
for q in range(3,202,2):
    for e in (2,4,8,16):
        for k in range(1,v2(q**e-1)+1):
            path = [1+((q**e-1)>>j) for j in range(k+1)]
            block = prod(F(x+1,x) for x in path[:-1])
            assert block == F((2**k)*path[-1],q**e)
            assert 1/block == F(q,path[-1])*F(q**(e-1),2**k)
print("PASS. Infinite arguments remain paper proofs.")
