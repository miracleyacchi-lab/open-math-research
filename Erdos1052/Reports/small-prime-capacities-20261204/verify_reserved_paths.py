"""Exact upper certificate when ordinary 3 and 13 are reserved by the sources."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import isqrt, prod
from pathlib import Path
import sys


def possibly_prime(n):
    """Only remove proven composites; extra entries preserve upper bounds."""
    return n >= 2 and all(n%d for d in range(2,min(300,isqrt(n))+1))


def fact_small(n):
    out = Counter()
    for p in range(2,isqrt(n)+1):
        while n % p == 0:
            n //= p
            out[p] += 1
    if n > 1:
        out[n] += 1
    return out


def reserved_upper(reserved):
    protected = {3,reserved}

    @cache
    def tail_cap(q, depth):
        own = Fraction(q+1,q)
        if q in protected:
            return own
        if depth == 0 or q >= 10000:
            return Fraction(q+1,q-1)
        # Any parent is M*q-1 with M=2 mod 6. No parent may supply 3 or 13.
        first_omitted = 38*q-1
        best = Fraction(first_omitted+1,first_omitted-1)
        for m in range(2,38,6):
            p = m*q-1
            if all((p+1)%r for r in protected) and possibly_prime(p):
                best = max(best,tail_cap(p,depth-1))
        return own * best

    finite = Fraction(1)
    for h in range(1,18):
        for w in range(9):
            p = 2**h*5**w-1
            if p not in (1,5) and (p==3 or p%3==1) and possibly_prime(p):
                finite *= tail_cap(p,4)
    # For every omitted leaf, log((p+1)/(p-1)) <= 3/(p+1).
    log_tail = 3*(Fraction(5,4*2**17)+Fraction(1,4*5**8))
    upper = finite/(1-log_tail)
    return upper


def relaxed_313():
    labels = {3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,
              823,997,1249,1279,1459,1993,1999,2539,2557,2917,4999,5119,8191}
    assert all(fact_small(p) == {p:1} and (p==3 or p%3==1) for p in labels)
    arrivals = Counter()
    for p in labels:
        arrivals.update(fact_small(p+1))
    assert arrivals[3] == arrivals[313] == 0
    assert all(q in labels and v==1 for q,v in arrivals.items() if q not in (2,5))
    assert fact_small(313+1)=={2:1,157:1} and fact_small(157+1)=={2:1,79:1}
    abundance = prod(Fraction(p+1,p) for p in labels)
    assert abundance > 2
    return abundance


def main():
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from verify_small_supply import known_controls
    known_controls()
    # An unrestricted example for the structural path inequality:
    bounds = {7:18420,13:19842,19:19243,31:19693,37:19763,79:19860,157:19987}
    for r, n in bounds.items():
        upper = reserved_upper(r)
        assert upper < Fraction(n,10000)
        assert Fraction(n,10000)*Fraction(2**11+1,2**11)*Fraction(5**6+1,5**6) < 2
        print('reserved',r,'cap less than',Fraction(n,10000))
    upper = reserved_upper(13)
    assert Fraction(9921,5000)*Fraction(129,128)*Fraction(5**6+1,5**6) < 2
    print('reserved {3,13}: denominator',upper.denominator,'numerator',upper.numerator)
    print('ratio < 9921/5000, a >= 7 and e >= 6 excluded')
    print('reserved {3,313} relaxed counterexample abundance',relaxed_313())
    print('RESERVED_PATHS_PASS')


if __name__=='__main__':
    main()
