"""Exact integer checks for packet cuts, mean-order identity and Gaussian obstruction."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import prod

KNOWN = (6, 60, 90, 87360, 146361946186458562560000)


@cache
def factor(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            n //= d
            out[d] = out.get(d, 0) + 1
        d = d + 1 if d == 2 else d + 2
    if n > 1:
        out[n] = 1
    return out


@cache
def divisors(n):
    ds = [1]
    for p, v in factor(n).items():
        ds = [d * p**j for d in ds for j in range(v+1)]
    return sorted(ds)


@cache
def phi(n):
    return prod(p**(v-1)*(p-1) for p, v in factor(n).items())


@cache
def cyclotomic(p, n):
    v, rem = divmod(p**n-1, prod(cyclotomic(p,d) for d in divisors(n) if d<n))
    assert rem == 0
    return v


def order_row(p, t):
    blocks = {}
    bad_product = 1
    for b in divisors(t):
        if (t//b) % 2 == 0:
            continue
        part = cyclotomic(p, 2*b)
        good = 1
        for q, v in factor(part).items():
            if q == 2 and b == 1:
                good *= 2**v
                continue
            order = next(d for d in divisors(2*b) if pow(p,d,q) == 1)
            if order == 2*b:
                assert (q-1) % (2*b) == 0
                good *= q**v
            else:
                assert q == 2 or t % q == 0
                bad_product *= q**v
        blocks[b] = (part,good)
    assert prod(part for part, _ in blocks.values()) == p**t+1
    assert (2*t) % bad_product == 0
    return blocks


def mean_identity(t):
    bs = [b for b in divisors(t) if (t//b) % 2]
    assert sum(phi(2*b) for b in bs) == t
    left = prod((t//b)**phi(2*b) for b in bs)
    right = 1
    for q, v in factor(t).items():
        if q == 2:
            continue
        power, rem = divmod(t*(q**v-1),q**v*(q-1))
        assert rem == 0
        right *= q**power
    assert left == right


def test_control(n):
    prime_powers = factor(n)
    arrivals = Counter()
    rows = []
    for p,t in prime_powers.items():
        arrivals.update(factor(p**t+1))
        rows.append(order_row(p,t))
        if p%2 and t >= 4 and t & (t-1) == 0:
            assert max(factor(p**t+1)) >= 6*t+1
    assert arrivals == Counter(factor(2*n))
    tests = 0
    for y in sorted({2*b for row in rows for b in row}):
        capacity = prod(q**v for q,v in arrivals.items() if q>=y)
        for size in range(len(rows)+1):
            for subset in combinations(rows,size):
                demanded = prod(good for row in subset for b,(_,good) in row.items() if 2*b>=y)
                assert capacity % demanded == 0
                tests += 1
    return tests


def two_valuation(n):
    return (n & -n).bit_length()-1


def gaussian_tests():
    total = 0
    for A in range(4,101,4):
        for c in range(1,51):
            for eps in (-1,1):
                real, imag = 1,1
                for _ in range(c):
                    real, imag = A*real-eps*imag,eps*real+A*imag
                # The constant coordinates are computed at A=0.
                real0,imag0 = [(1,1),(-1,1),(-1,-1),(1,-1)][eps*c%4]
                assert two_valuation(real-real0) == two_valuation(imag-imag0) == two_valuation(c)+two_valuation(A)
                assert abs(real)!=1 and abs(imag)!=1
                total += 1
    return total


def dyadic_tests():
    total = 0
    for x in range(3,100,2):
        for j in range(2,12):
            t=2**j
            residual=(x**t+1)//2
            for q in (2*t+1,4*t+1):
                if factor(q) == {q:1}:
                    while residual%q==0:
                        residual//=q
            assert residual>1
            total += 1
    return total


if __name__ == '__main__':
    for t in range(1,501):
        mean_identity(t)
    for p in (2,3,5,7,11,13):
        for t in range(1,13):
            order_row(p,t)
    print('500 exact mean-order identities; 72 primary rows')
    for n in KNOWN:
        print(n,'support subset-threshold divisibility checks',test_control(n))
    print('Gaussian coordinate tests',gaussian_tests(),'dyadic large-factor witnesses',dyadic_tests())
