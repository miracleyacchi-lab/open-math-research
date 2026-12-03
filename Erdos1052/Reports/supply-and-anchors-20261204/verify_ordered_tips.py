"""Exhaust H2 singleton anchor paths by generating successors from unspent tips."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import prod


@lru_cache(maxsize=100_000)
def prime_candidate(n):
    # A failed test is a compositeness proof. Passing may keep extra branches.
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    odd, twos = n - 1, 0
    while odd % 2 == 0:
        odd //= 2
        twos += 1
    for base in (2, 3, 5):
        z = pow(base, odd, n)
        if z == 1 or z == n - 1:
            continue
        for _ in range(twos - 1):
            z = z*z % n
            if z == n - 1:
                break
        else:
            return False
    return True


def base5_floorlog(n):
    k = 0
    while n >= 5:
        n //= 5
        k += 1
    return k


def source_charge(a):
    if a % 4 != 2:
        return 0
    n = 1
    while a % 5 == 0:
        a //= 5
        n += 1
    return n


def next_root_cap(C, r, H, exponent_min):
    """Greatest integer x>=2 that could satisfy ((x+1)/(x-1))^r > gap."""
    cn, cd = C.numerator, C.denominator
    assert cn < 2*cd
    fmin = 5**exponent_min
    while cn * (fmin+1) >= 2*cd*fmin:
        fmin *= 5
    a = max(11, H+r)
    p2 = 1 << a
    while 2*p2*cd <= cn*(p2+1):
        p2 *= 2
    gap_n, gap_d = 0, 1
    while True:
        f = fmin
        while 2*p2*cd*f <= cn*(p2+1)*(f+1):
            f *= 5
        num, den = 2*p2*cd*f, cn*(p2+1)*(f+1)
        if gap_n == 0 or num*gap_d < den*gap_n:
            gap_n, gap_d = num, den
        if f == fmin:
            break
        p2 *= 2
    if r == 1:
        return (gap_n + gap_d - 1) // (gap_n - gap_d)
    hi = 2 + 2*r*gap_n // (gap_n-gap_d)
    lo = 1
    while hi - lo > 1:
        mid = (hi+lo)//2
        if (mid+1)**r * gap_d > gap_n*(mid-1)**r:
            lo = mid
        else:
            hi = mid
    return lo


def search(m, prune_last=True, exponent_min=41):
    stat = Counter()

    def visit(r, last, tips, used, C, H, W):
        stat['nodes'] += 1
        if not r:
            stat['complete'] += 1
            e = W + source_charge(H)
            stat['max_e_complete'] = max(stat['max_e_complete'], e)
            if e >= exponent_min and H >= 11:
                stat['supply_eligible'] += 1
                if C*(1+Fraction(1,5**e)) == Fraction(2**(H+1),2**H+1):
                    N = (2**H)*(5**e)*prod(used - {3,5})*3
                    assert N == 146361946186458562560000 and m == 7 and e == 4
                    stat['wall'] += 1
            return
        cap = next_root_cap(C, r, H, exponent_min)
        stat['max_cap'] = max(stat['max_cap'], cap)
        if cap <= last:
            return
        min_w = 0
        if r == 1 and prune_last:
            # A true root b has length l < b-1 by Fermat. The bound on the
            # binary five-valuation only needs an upper bound on H+h+l.
            max_a = H + (cap+1).bit_length() + cap
            max_binary_charge = 1 + base5_floorlog(max_a)
            min_w = max(0, exponent_min-W-max_binary_charge)
            if 2*5**min_w > cap+1:
                stat['shortfall'] += 1
                return
        for mask in range(1<<len(tips)):
            available = tuple(t for j,t in enumerate(tips) if not (mask >> j & 1))
            J = prod(t for j,t in enumerate(tips) if mask >> j & 1)
            w = min_w
            v = J*5**w
            while 2*v <= cap+1:
                h, b = 1, 2*v-1
                while b <= cap:
                    if (b > last and b not in used and
                        (h != 1 or w + mask.bit_count() != 1) and prime_candidate(b)):
                        path = set()
                        p = b
                        while p not in used and prime_candidate(p):
                            path.add(p)
                            l = len(path)-1
                            new_C = C*Fraction((1<<l)*(b+1),p)
                            if new_C >= 2:
                                break
                            visit(r-1,b,available+(p,),used|path,new_C,H+h+l,W+w)
                            p = 2*p-1
                    h += 1
                    b = 2*b + 1
                w += 1
                v *= 5

    visit(m-2,5,(3,),{3,5},Fraction(4,3),2,0)
    return dict(sorted(stat.items()))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('first',type=int)
    parser.add_argument('last',type=int)
    parser.add_argument('--all-leaves',action='store_true')
    parser.add_argument('--emin',type=int,default=41)
    args = parser.parse_args()
    assert args.emin >= 2 and 2 <= args.first <= args.last < 75
    for m in range(args.first,args.last+1):
        print(m,search(m,not args.all_leaves,args.emin),flush=True)
