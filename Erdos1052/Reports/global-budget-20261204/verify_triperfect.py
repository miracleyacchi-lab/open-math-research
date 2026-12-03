"""Integer upper certificate for odd-part squarefree except at one prime."""
from fractions import Fraction as F
from math import isqrt

T = 12000
scale = 10 ** 9


def ceil(x):
    return -(-x.numerator // x.denominator)


def primes_to(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for d in range(2, isqrt(limit) + 1):
        if sieve[d]:
            for v in range(d*d, limit + 1, d):
                sieve[v] = 0
    return [p for p in range(3, limit + 1, 2) if sieve[p]]


primes = primes_to(T)


def exp_upper(x):
    acc = term = F(1)
    for i in range(1, 13):
        term *= x / i
        acc += term
    assert 0 <= x < 14
    return acc + (term * x / 13) / (1 - x / 14)


def leaf_tail(ell):
    # Sum of 1/(2^h ell^w), h>=1, 2^h ell^w>T+1. ell=0 retains w=0 only.
    weight = F(0)
    power = 1
    while power <= T + 1:
        h = max(1, ((T + 1) // power).bit_length())
        weight += F(1, (1 << (h - 1)) * power)
        if not ell:
            break
        power *= ell
    if ell:
        weight += F(ell, power * (ell - 1))
    return F(2 * (T + 2), T) * weight


def chain_log(ell):
    chain = {}
    second_at_three = 0
    leaves = []
    for q in reversed(primes):
        if q == ell:
            continue
        k = (T + 1) // (2*q) + 1
        outside = ceil(F(2 * scale, 2*k*q - 2))
        candidates = [outside, outside]
        candidates.extend(chain[p] for p in range(2*q-1, T+1, 2*q) if p in chain)
        if q == 3:
            candidates.sort(reverse=True)
            second_at_three = candidates[1]
        log_cost = ceil(scale * (F(1,q) - F(1,2*q*q) + F(1,3*q**3)))
        chain[q] = log_cost + max(candidates)
        v = q + 1
        while v % 2 == 0:
            v //= 2
        while ell and v % ell == 0:
            v //= ell
        if v == 1:
            leaves.append(q)
    return F(sum(chain[p] for p in leaves) + second_at_three, scale) + leaf_tail(ell)


def main():
    # For all a<=4 and k=3 the odd-prime count is <=4.
    assert F(3,2)*F(4,3)*F(6,5)*F(8,7)*F(12,11) < 3
    binary = F(33,32)
    by_prime = []
    for ell in (p for p in primes if p < 101):
        log_bound = chain_log(ell)
        upper = binary * (1 + F(1,ell*ell)) * exp_upper(log_bound)
        by_prime.append((upper, ell))
        assert upper < 3
    worst, ell = max(by_prime)
    generic = chain_log(0)
    squarefree = binary * exp_upper(generic)
    # For ell>=101 count every positive-w leaf and every upwards path.
    large = binary * (1 + F(1,101**2)) * exp_upper(generic + F(202,10000))
    assert squarefree < 3 and large < 3
    for name, bound in [('primes below 101, maximum at '+str(ell),worst),
                        ('all primes at least 101',large),('squarefree odd part',squarefree)]:
        print(name, 'upper bound', str(ceil(10**6*bound))+'/1000000')
    print('TRIPERFECT_CHAINS_PASS')


if __name__ == '__main__':
    main()
