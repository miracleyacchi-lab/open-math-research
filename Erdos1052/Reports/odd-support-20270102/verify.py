"""Necessary primes in a unitary perfect number. Python 3.9+, no packages.
All strict tests use integers/Fraction. A downward-rounded subtraction is
always subtracted FROM an upper bound. Numeric displays are for readers only.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Please run with assertions enabled.")

D = 1 << 56
BONUS = F(1, 128)  # twice the assumed sum over even exponents
LOCAL = (0, 2, F(13, 8), F(5, 4), F(29, 16))
GLOBAL = (0, 2, F(146, 100), F(104, 100), F(173, 100))
FIVE = (0, 2, F(116, 100), F(84, 100), F(166, 100))
CAPS = {8: F(46, 100), 16: F(30, 100), 32: F(26, 100),
        64: F(22, 100), 128: F(19, 100)}
TAU = F(12, 100)


def up(x):
    return -((-x * D) // 1)


def down(x):
    return (x * D) // 1


def display(x):
    return str((10**6 * x) // 1)  # floor, only for logging


@lru_cache(None)
def odd_prime(x):
    return x >= 3 and x % 2 == 1 and all(x % k for k in range(3, isqrt(x)+1, 2))


def odd_power(x):
    if x < 3 or x % 2 == 0:
        return False
    for p in range(3, isqrt(x)+1, 2):
        if x % p == 0:
            while x % p == 0:
                x //= p
            return x == 1
    return True


def fixed(k, x, y, last=1, chosen=()):
    """Ascending odd prime powers. Remaining ratio x/y, v2 budget k."""
    if x == y:
        if k == 0:
            yield chosen
        return
    if k == 0:
        return
    if k == 1:
        n, rem = divmod(y, x-y)
        if not rem and n > last and n % 4 == 1 and odd_power(n) and gcd(prod(chosen), n) == 1:
            yield chosen + (n,)
        return
    n = last + 2
    while (n+1)**k * y >= n**k * x:
        if y*(n+1) <= x*n and gcd(prod(chosen), n) == 1 and odd_power(n):
            j = ((n+1) & -(n+1)).bit_length()-1
            if j <= k:
                yield from fixed(k-j, x*n, y*(n+1), n, chosen+(n,))
        n += 2


def smooth(R, M):
    """All positive integers <= M supported by R (including 1)."""
    ds = [1]
    for r in R:
        for d in ds[:]:
            while d*r <= M:
                d *= r
                ds.append(d)
    return ds


def multipliers(R, M):
    """Even t <= M with odd part on R and t = 2 mod 3."""
    for d in smooth(R, M//2):
        t = (2 if d % 3 == 1 else 4) * d
        while t <= M:
            yield t
            t *= 4


def coeff(R):
    assert all(q > 3 for q in R) and len(set(R)) == len(R)
    P = prod((F(q, q-1) for q in R), start=F(1))
    J = prod((F(q, q-1 if q % 3 == 1 else q+1) for q in R), start=F(1))
    return P/2+J/6, P/2-J/6


@lru_cache(None)
def slope(R, V, H):
    C, Cm = coeff(R)
    saving = [0]*5
    c = [down(2-v) for v in V]
    for t in multipliers(R, H):
        for i in range(1, 5):
            saving[i] += c[(i*t-1) % 5] // t
    slack = min([2-2*Cm] + [V[i]-2*C+F(saving[i], D) for i in range(1, 5)])
    return slack, C


@lru_cache(None)
def old(R, V, B, T):
    """p>B with p+1 supported on 2 and R, p=1 mod 3."""
    C, _ = coeff(R)
    small = mass = 0
    for t in multipliers(R, T):
        small += D // t
        if t-1 > B and odd_prime(t-1):
            mass += up(F(V[(t-1) % 5], t-2))
    return F(mass, D) + 2*(1+F(2, T))*(C-F(small, D))


def remainder(Y, C, t):
    """Upper bound per unit of reciprocal mass for >=2 new factors."""
    return C*(1+F(1, Y))*(t+F(1, Y))/(1-t)


def baseline(seed, B, exclude):
    R = [seed] if seed else []
    for p in range(7, B+1, 6):
        if p == exclude or not odd_prime(p):
            continue
        n = p+1
        for q in [2]+R:
            while n % q == 0:
                n //= q
        if n == 1:
            R.append(p)
    return tuple(sorted(R))


def outside(seed):
    # If seed=5, we are in the branch 5 repeated, 7 absent.
    B = 1 << 15
    R = baseline(seed, B, 7 if seed == 5 else None)
    V = FIVE if seed == 5 else GLOBAL
    slack, C = slope(R, V, 1 << 17)
    E = old(R, V, B, 1 << 23) + BONUS + (0 if seed else F(2, 128))
    limit = TAU * (slack - remainder(128, C, TAU))
    assert E < limit
    print("support", seed, len(R), display(E), display(limit), display(limit-E))
    if seed == 5:
        # log(3/2) >= 2/5
        assert sum(F(1, q) for q in R if q != 5)+TAU+F(1, 125)+F(1, 256) < F(2, 5)
    else:
        for Y, cap in CAPS.items():
            assert sum(F(1, q) for q in R if q > Y)+TAU < cap


def usable(U, R, Y, T):
    """Overestimate the weight assigned to small unspent simple primes."""
    total = F(0)
    for r in U:
        cost = F(2, T)
        for p in range(2*r-1, T+1, 2*r):
            if p <= Y or not odd_prime(p):
                continue
            n = (p+1)//r
            while n % 2 == 0:
                n //= 2
            for q in U:
                if q != r and n % q == 0:
                    n //= q
            for q in R:
                while n % q == 0:
                    n //= q
            if n == 1 or n > Y:
                cost = max(cost, F(2, p-1))
                break
        total += cost
    return total


def advance(state, X):
    """Try all primes in (X,2X]. Odd part of p+1 uses only primes <= X."""
    states = [state]
    for p in range(X+1, 2*X, 2):
        if not odd_prime(p):
            continue
        n = p+1
        while n % 2 == 0:
            n //= 2
        for A, B, U, R in states[:]:
            m = n
            for q in R:
                while m % q == 0:
                    m //= q
            used = tuple(q for q in U if m % q == 0)
            if m != prod(used):
                continue
            left = tuple(q for q in U if q not in used)
            if A*(p+1) < 2*B*p:
                states.append((A*(p+1), B*p, left+(p,), R))
            states.append((A, B, left, R+(p,)))
    return states


def reject(state, Y, no5):
    A, B, U, R = state
    T = max(1024, 16*Y)
    E = usable(U, R, Y, T) + old(R, LOCAL, Y, T) + BONUS
    slack, C = slope(R, LOCAL, 1024)
    # A global bound on the reciprocal sum or a local first-crossing test.
    good = no5 and slack - remainder(Y, C, CAPS[Y]) > F(1, Y)
    if not good:
        for i in range(1, 51):
            t = F(i, 100)
            gap = slack - remainder(Y, C, t)
            if gap > F(1, Y) and E < t*gap:
                good = True
                break
    if not good:
        return False
    return 1-F(A, 2*B) > E+sum(F(1, r**3) for r in R)+F(1, 256)


def local(case):
    initial = (1, 1, (), ()) if case == 0 else (4, 3, (3,), ())
    states = [initial]
    for Y in CAPS:
        trials = [z for s in states for z in advance(s, Y//2)]
        if Y == 8:
            if case == 2:  # 3 and 5 simple, 7 absent
                trials = [z for z in trials if z == (24, 15, (5,), ())]
            else:
                trials = [z for z in trials if z[1] % 5 and 5 not in z[3]]
        states = [z for z in trials if not reject(z, Y, case != 2)]
        print("local", case, Y, len(trials), len(states))
        if not states:
            return
    raise AssertionError((case, states[:2]))


if __name__ == "__main__":
    result = []
    for a in range(1, 8):
        for powers in fixed(a+1, 2**(a+1), 2**a+1):
            result.append(2**a * prod(powers))
    print("small", sorted(result))
    assert sorted(result) == [6, 60, 90, 87360]
    print("support seed count floor(1e6*E) floor(1e6*limit) floor(1e6*margin)")
    outside(None)
    for s in range(11, 129, 6):
        if odd_prime(s) and (s+1) % 9:
            outside(s)
    outside(5)
    print("local case Y candidates survivors")
    for case in range(3):
        local(case)
    print("OK")
