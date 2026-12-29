"""Exact verifier for the theorem in split21.md. Standard Python 3.10+, no data files."""
from collections import Counter
from fractions import Fraction as Rat
from itertools import combinations
from math import prod

K = 20                 # number of split bases to exclude
B = 150_000            # finite d = y+1 window
FIRST, U = 31, 700     # initial decision threshold, explicit price threshold
Q = 10**12             # integer units per unit of log abundance
GOAL = 693 * (Q // 1000)


def ceildiv(x, y):
    return (x+y-1)//y


def log_upper(x, y):
    """Ceiling of Q times the cubic upper bound for log(1+x/y)."""
    return ceildiv(Q*x*(6*y*y-3*x*y+2*x*x), 6*y**3)


def sieve(b):
    is_prime = bytearray([1])*(b+1)
    is_prime[0:2] = bytes(2)
    for p in range(2, b+1):
        if p*p > b:
            break
        if is_prime[p]:
            for v in range(p*p, b+1, p):
                is_prime[v] = 0
    base = [0]*(b+1)
    primes = [p for p in range(2,b+1) if is_prime[p]]
    for p in primes:
        v = p
        while v <= b:
            base[v] = p
            v *= p
    return base, [p for p in primes if 5 <= p <= U]


base, primes = sieve(B)


def path_cost(d, S):
    x = d-1
    if d % 3 != 2 or not base[x] or base[x] in S:
        return 0
    seen = set()
    k = 1
    while True:
        seen.add(base[x])
        y = 2*x-1
        if y > B:
            return log_upper(2, d-2)
        if not base[y] or base[y] in seen or base[y] in S:
            return log_upper(8*k-3, 4*x-1)
        x, k = y, 2*k


def tail(mass):
    return ceildiv(mass*2*B, B-2)


def score(S, L, square):
    """Bound Q log of the odd-part abundance for all completions of S."""
    free = K-len(S)
    R = S-{5} if square else S
    M = ceildiv(Q*prod(R), prod(q-1 for q in R))
    # Enumerate 2^h times an R-smooth odd d', h>=1.
    D = [2]
    for q in sorted(R | {2}):
        old_length = len(D)
        for i in range(old_length):
            z = D[i]*q
            while z <= B:
                D.append(z)
                z *= q
    D.sort()
    by_base = {}
    for d in D:
        cost = path_cost(d, S)
        if cost:
            p = base[d-1]
            by_base[p] = max(cost, by_base.get(p,0))
    value = sum(by_base.values()) + tail(M-sum(Q//d for d in D))
    for q in S:
        value += log_upper(1, 625 if q == 5 and not square else q*q)
    if square:
        value += (log_upper(2,78) if 19 in S else log_upper(29,291)) + log_upper(2,78)
    if free == 0:
        return value

    candidates = [q for q in primes if q > L]
    least = candidates[:free]
    assert len(least) == free
    delta = ceildiv(Q*prod(least),prod(q-1 for q in least))-Q-sum(Q//(q-1) for q in least)
    value += ceildiv(delta*M*4*L*L, Q*3*(L*L-1))  # >=2 distinct unknown primes
    cheap = value + sum(ceildiv(M*4*L,3*(q-1)*(L-1))+ceildiv(Q,q*q) for q in least)
    if cheap < GOAL:
        return cheap

    # Prices for exactly one unknown base. Unknown q > U are handled together.
    prices = [ceildiv(M*4*U, 3*U*(U-1))+ceildiv(Q,U*U)]*free
    for q in candidates:
        z = q
        cost = 0
        mass = ceildiv(M,q-1)
        while 2*z <= B:
            for d in D:
                w = d*z
                if w > B:
                    break
                mass -= Q//w
                cost += path_cost(w,S)
            z *= q
        prices.append(log_upper(1,q*q)+cost+tail(mass)-by_base.get(q,0))
    return value + sum(sorted(prices, reverse=True)[:free])


nodes = Counter()
closed = Counter()


def cover(S, L, square):
    nodes[L] += 1
    bound = score(S,L,square)
    if bound < GOAL:
        closed[L] += 1
        return bound
    p = next(q for q in primes if q > L)
    if len(S) >= K:
        raise ArithmeticError((S,L,square,bound))
    return max(cover(S,L=p,square=square), cover(S|{p},L=p,square=square))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Use standard Python with assertions enabled")
    # Elementary small-a exclusion and lower bound for log(2).
    for a in range(2,16,2):
        assert (1+Rat(1,2**a))*prod(Rat(6*i+2,6*i+1) for i in range(1,a+2)) < 2
    lower = 2*sum(Rat(1, (2*i+1)*3**(2*i+1)) for i in range(5))
    assert Rat(693,1000)+Rat(1,2**16) < lower
    initial = [q for q in primes if q<=FIRST]
    best = 0
    for count in range(len(initial)+1):
        for group in combinations(initial,count):
            S = set(group)
            for square in ([False,True] if 5 in S else [False]):
                best = max(best, cover(S,FIRST,square))
    assert best < GOAL
    assert nodes[FIRST] == 768
    assert sum(nodes.values())+nodes[FIRST] == 2*sum(closed.values())
    print("K, B, FIRST, U, Q =",K,B,FIRST,U,Q)
    print("Visited nodes by threshold",sorted(nodes.items()))
    print("Certified leaves by threshold",sorted(closed.items()))
    print("Visited nodes, certified leaves",sum(nodes.values()),sum(closed.values()))
    print("Maximum upper bound in units of 1/Q =",best)
    print("PASS. At least", K+1, "split odd primes if 3 does not divide a unitary perfect number.")
