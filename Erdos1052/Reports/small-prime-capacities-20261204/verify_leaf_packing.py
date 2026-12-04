"""Exact rectangular residue counts and dyadic/five-adic leaf packing controls."""
from fractions import Fraction
from functools import reduce
from math import lcm, prod
from operator import and_
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'joint-budgets-20261204'))
import verify_joint_grid as grid


def order(b, r):
    x = b % r
    k = 1
    while x != 1:
        x = x*b % r
        k += 1
    return k


def admissible_density(primes):
    a = lcm(*(order(2, r) for r in primes))
    b = lcm(*(order(5, r) for r in primes))
    rows = []
    for r in primes:
        period = order(5, r)
        repeat = ((1 << b) - 1) // ((1 << period)-1)
        masks = []
        for h in range(order(2,r)):
            bits = sum(1 << w for w in range(period) if pow(2,h,r)*pow(5,w,r) % r != 1)
            masks.append(bits*repeat)
        rows.append(masks)
    count = sum(reduce(and_,(m[h % len(m)] for m in rows)).bit_count() for h in range(a))
    return a,b,count


def check(labels):
    mixed = []
    mersenne = []
    for p in labels:
        fac = grid.factors.get(p+1)
        if fac is None:
            n = p+1
            fac = {}
            for b in (2,5):
                while n % b == 0:
                    fac[b] = fac.get(b,0)+1
                    n //= b
            if n != 1:
                continue
        if set(fac) <= {2,5}:
            h,w = fac[2],fac.get(5,0)
            if w:
                mixed.append((h,w))
            else:
                mersenne.append(h)
    assert len(set(mersenne)) == len(mersenne)
    assert all(h >= 2 and all(h % k for k in range(2,h)) for h in mersenne)
    assert all((h+w)%2==1 for h,w in mixed)
    l = len(mixed)
    h,w = sum(i for i,j in mixed),sum(j for i,j in mixed)
    assert min(9*(2*h-l)*w,9*h*(2*w-l)) >= 8*l**3
    return l,len(mersenne)


def main():
    primes = (3,7,11,13,17,19,23,29,31)
    for j in (1,2,4,6,8,9):
        a,b,d = admissible_density(primes[:j])
        if j<=4:
            brute=sum(all(pow(2,h,r)*pow(5,w,r)%r!=1 for r in primes[:j])
                      for h in range(a) for w in range(b))
            assert d==brute
        print('Q, periods, occupied, total, density',primes[j-1],a,b,d,a*b,Fraction(d,a*b))
    grid.test_certificates()
    tested = 0
    fives = sorted(e for e in range(41,101) if grid.allowed_five(e))
    for a in grid.data['binary']:
        for e in fives:
            if e%2 and not grid.odd_branch(a):
                continue
            check(grid.forest(2,a)|grid.forest(5,e))
            tested += 1
    assert tested == 2700
    print('joint candidate closures:',tested)
    for a,e in ((1122,43),(978,46)):
        print('a,e, mixed and Mersenne leaves',a,e,check(grid.forest(2,a)|grid.forest(5,e)))
    known = ((6,{2:1,3:1}),(60,{2:2,3:1,5:1}),(90,{2:1,3:2,5:1}),
             (87360,{2:6,3:1,5:1,7:1,13:1}),
             (146361946186458562560000,{2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}))
    for n,fac in known:
        assert prod(p**e for p,e in fac.items())==n
        assert prod(p**e+1 for p,e in fac.items())==2*n
        print('known N, singletons, mixed and Mersenne leaves',n,check(p for p,e in fac.items() if e == 1 and p not in (2,5)))


if __name__ == '__main__':
    main()
