"""Exclude two senders in patterns I and III. Force sender 7687 in II."""
from parents import (F, odd_prime, multipliers, coeff, Y, cap,
                     remainder)
from verify import up, D
from functools import lru_cache
from math import prod

LIMIT = 2**20
L2 = 4096
T2 = 2**28
U = (487, 823, 991, 1951, 3967)
SIMPLE = (3, 5, 7, 13, 103, 487, 823, 991, 1951, 3967)
GAP = 1-F(prod(q+1 for q in SIMPLE),2*prod(SIMPLE))
EXCLUDED = set(SIMPLE) | {31, 61, 127}
# Primes 7 and 13 etc. that are already paid are not needed as witnesses
# below: it suffices to use primes absent in the three patterns.


def extend(cut):
    possible = {31, 61, 127, 3967, 487, 823, 991, 1951}
    for p in range(4099, cut+1, 6):
        if supported(p+1, possible) and odd_prime(p):
            possible.add(p)
    return possible


def supported(n, possible):
    while n % 2 == 0:
        n //= 2
    for r in possible:
        while n % r == 0:
            n //= r
        if n == 1:
            return True
    return False


def order(p, q):
    return next(i for i in range(1, q) if pow(p, i, q) == 1)


def necessary_divisors(p):
    required = set()
    for q in (31, 61):
        h = order(p, q)
        if h % 4 != 2:
            return None
        d = h//2
        for r in (3, 5):
            if d % r == 0:
                required.add(r)
        if (pow(p,d,q**5)+1) % (q**5):
            required.add(q)
    return required


def witness(p):
    req = necessary_divisors(p)
    if req is None:
        return
    for r in sorted(req):
        for q in range(2*r+1,4097,2*r):
            if q not in EXCLUDED and pow(p,r,q) == q-1 and odd_prime(q):
                print("forced absent",p,r,q)
                return
    raise AssertionError((p,req))


def common():
    # Any factor outside 2,31,61 has size <= (LIMIT+1)/62.
    small = extend((LIMIT+1)//62)
    a = set()
    for q in (31,61):
        for p in range(2*q-1, LIMIT+1, 6*q):
            if Y < p and supported(p+1, small) and odd_prime(p):
                a.add(p)
    for p in sorted(a):
        witness(p)
    print("tested when 31 or 61 divides p+1",len(a))
    # If D(N)=0, every prime can be treated by the full closure.
    b = extend(LIMIT)
    assert a <= b
    for p in sorted(b-a):
        if p > Y:
            witness(p)
    print("additional tests when D(N)=0",len([p for p in b-a if p>Y]))


@lru_cache(None)
def choices(R):
    return sorted(multipliers(R,L2))


@lru_cache(None)
def W(q,R,j=4):
    if j == 0 or q > 2**23:
        return F(2,q-1)
    best = F(2,L2*q-2)
    for k in choices(R):
        if F(2,k*q-2) <= best:
            break
        if odd_prime(k*q-1):
            best = max(best,W(k*q-1,R,j-1))
    return F(1,q)+best


def initial(R, U):
    C, Cm = coeff(R)
    cost = remainder(Y,C,cap(Y))
    assert 2*C-1+cost+F(2,Y) < 1
    assert 2*Cm+cost+F(1,Y) < 2
    total = removed = 0
    for t in multipliers(R,T2):
        removed += D//t
        if t > Y+1 and odd_prime(t-1):
            total += up(W(t-1,R))
    v = F(total,D)+2*(1+F(2,T2))*(C-F(removed,D))
    for q in U:
        h = min([p for p in U if p != q]+[Y])
        best = max(F(2,2*h*q-2),F(2,L2*q-2))
        for k in choices(R):
            if k*q-1 <= Y:
                continue
            if F(2,k*q-2) <= best:
                break
            if odd_prime(k*q-1):
                best = max(best,W(k*q-1,R))
        v += best
    return v


def repeated_7687(R):
    q = 7687
    C, _ = coeff(R)
    return (F(1,q**3)+W(2*q-1,R)
            +(2*C-1+remainder(Y,C,cap(Y)))/(q-1))


def check():
    # R now omits 31 and 61. A shared sender with 31 or 61 dividing p+1
    # must be above LIMIT. A sender with neither is in the usual bound.
    common_cost = F(2,LIMIT)
    fixed = sum(F(1,q**7) for q in (31,61))+F(1,2**58)+F(2,2**18)
    for R in ((),(127,)):
        b = initial(R,U)+fixed+common_cost+sum(F(1,q**3) for q in R)
        if not R:
            z = W(7687,R)
        else:
            # simple sender other than 7687, or repeated 7687
            z = max([W(p,R) for p in (7873,59581,63487,123007,253951)]
                     +[repeated_7687(R)])
        print("pair",R,"gap,upper,margin x1e9",
              *(x*10**9//1 for x in (GAP,b+z,GAP-b-z)))
        assert b+z < GAP


if __name__ == '__main__':
    common()
    check()
    print("OK")
