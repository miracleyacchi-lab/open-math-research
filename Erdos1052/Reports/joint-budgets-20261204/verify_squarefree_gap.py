"""Exclude an entire rational interval for hereditary prime sets of unit capacity.

Primality rejection uses compositeness witnesses only. A probable prime that
is composite enlarges the search. Integer bounds are derived in SQUAREFREE_GAP.md.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod


@cache
def possible_prime(n):
    """Always retain primes, via strong probable-prime tests and small divisors."""
    for a in (2, 3, 5, 7, 11, 13, 17):
        if n == a:
            return True
        if n % a == 0:
            return False
    d = n-1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17):
        x = pow(a, d, n)
        if x in (1, n-1):
            continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1:
                break
        else:
            return False
    return True


def certify(ceiling, epsilon, *, verbose=False):
    threshold = ceiling-epsilon
    stats = Counter()
    largest = Fraction(1)
    largest_path = ()
    widest = 0

    def visit(current, tips, path):
        nonlocal largest, largest_path, widest
        stats['nodes'] += 1
        if current >= ceiling:
            return
        if current > largest:
            largest, largest_path = current, path
        if current >= threshold:
            raise AssertionError((current, ceiling, path))
        cap = 1 + threshold*(2*len(tips)+4)/(threshold-current)
        highest = cap.numerator // cap.denominator
        widest = max(widest, highest)
        last = path[-1] if path else 1
        for k in range(len(tips)+1):
            for subset in combinations(tips, k):
                n = 2*prod(subset)
                while n-1 <= last:
                    n *= 2
                while n-1 <= highest:
                    q = n-1
                    if possible_prime(q):
                        remaining = tuple(p for p in tips if p not in subset)
                        visit(current*Fraction(n,q),remaining+(q,),path+(q,))
                    n *= 2

    visit(Fraction(1), (), ())
    print('ceiling',ceiling,'epsilon',epsilon,'nodes',stats['nodes'],
          'maximum admissible next-label bound',widest,flush=True)
    if verbose:
        print('largest visited below ceiling',largest,'path',largest_path,flush=True)
    return largest


if __name__ == '__main__':
    epsilon = Fraction(1, 10**12)
    for a in range(1,44):
        certify(Fraction(2**(a+1), 2**a+1), epsilon)
    certify(Fraction(2), epsilon, verbose=True)
