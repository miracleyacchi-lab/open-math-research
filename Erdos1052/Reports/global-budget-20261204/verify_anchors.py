"""Exact checks for anchors and direct collisions. All divisions in the tests are exact."""
from fractions import Fraction
from math import gcd, isqrt, prod

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def anchors(factors):
    return sorted(p for p, t in factors.items() if p != 2 and
                  (t != 1 or (p + 1) % 4 != 2 or not prime((p + 1) // 2)))

def run_product(b, t, length):
    path = [1 + (2**j) * (b - 1) for j in range(length + 1)]
    factor = Fraction(b**t + 1, b**t)
    actual = factor * prod(Fraction(x + 1, x) for x in path[1:])
    assert actual == factor * Fraction(2**length * b, path[-1])
    assert actual < Fraction(b + 1, b - 1)
    return actual

examples = [
    (6, {2: 1, 3: 1}),
    (60, {2: 2, 3: 1, 5: 1}),
    (90, {2: 1, 3: 2, 5: 1}),
    (87360, {2: 6, 3: 1, 5: 1, 7: 1, 13: 1}),
    (146361946186458562560000, {2: 18, 3: 1, 5: 4, 7: 1, 11: 1, 13: 1,
                               19: 1, 37: 1, 79: 1, 109: 1, 157: 1, 313: 1}),
]
for n, factors in examples:
    assert all(prime(p) for p in factors)
    assert prod(p**t for p, t in factors.items()) == n
    assert prod(p**t + 1 for p, t in factors.items()) == 2*n
    print(n, anchors(factors))
assert [len(anchors(f)) for _, f in examples[:4]] == [1, 1, 1, 2]
assert len(anchors(examples[-1][1])) > 2
assert run_product(3, 1, 1) * run_product(7, 1, 1) == Fraction(128, 65)
for b in (3, 5, 7, 11, 13, 17, 19, 23):
    assert (1 + 2**(b-1)*(b-1)) % b == 0
    for t in range(1, 8):
        for length in range(20):
            run_product(b, t, length)

# A real, small binary source. Its roots and descendants are computed here.
def ordinary_factors(n):
    factors = set()
    for p in range(2, isqrt(n) + 1):
        while n % p == 0:
            factors.add(p)
            n //= p
    if n > 1:
        factors.add(n)
    return factors - {2, 5}

def closure(source):
    vertices = set()
    todo = ordinary_factors(source)
    while todo:
        p = todo.pop()
        if p not in vertices:
            vertices.add(p)
            todo.update(ordinary_factors(p + 1) - vertices)
    return vertices

binary = closure(2**22 + 1)
assert binary == {7, 19, 151, 199, 397, 2113}
def order(p):
    return next(m for m in range(1, p) if pow(5, m, p) == 1)
blocked = {order(p)//2 for p in binary if order(p) % 4 == 2 and prime(order(p)//2)}
assert 43 not in blocked and gcd(5**43+1, prod(binary)) == 1
# A divisor of the five-source (5^43+1) gives 7 deeper in that closure.
assert prime(9547) and (5**43 + 1) % 9547 == 0 and (9547 + 1) % 7 == 0
print('s=11 actual binary labels, blocked odd primes',sorted(binary),sorted(blocked))
print('EXACT_ANCHOR_AND_ORDER_TESTS_PASS')
