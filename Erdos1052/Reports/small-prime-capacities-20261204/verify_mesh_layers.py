"""Exact growing-cutoff supplies at the stored basic mesh cutoffs."""
from math import isqrt
from verify_mesh_capacities import prime_flags, binary_val, val, val_upper, known_controls


def cube_floor(b):
    lo, hi = 0, b
    while hi-lo>1:
        mid = (hi+lo)//2
        if mid**3 <= b:
            lo = mid
        else:
            hi = mid
    return lo


def check(b):
    flags = prime_flags(b)
    primes = [p for p in range(3,b+1,2) if flags[p]]
    rlist = [r for r in primes if r<=cube_floor(b)]
    cutoff = 2*b-1
    factors = [(p,p**max(1,val_upper(cutoff,p))) for p in primes]
    a = sum(val(u+1,2) for _,u in factors)-1
    total = minimum = distinct = 0
    for r in rlist:
        target = val_upper(cutoff,r)
        odd = sum(val(u+1,r) for _,u in factors)
        direct = binary_val(a,r)
        tail = sum(val(p+1,r) for p in primes if p>isqrt(2*b))
        assert odd>=tail
        total += max(0,odd+direct-target)
        minimum += max(0,tail-target)
        distinct += tail>target
    print('B, cutoff-prime, primes tested, forced receivers, tail lower, actual',
          b, cube_floor(b), len(rlist), distinct, minimum, total)
    assert minimum>0 and distinct==len(rlist) and minimum<=total


if __name__=='__main__':
    known_controls()
    for b in (10000,100000,1000000):
        check(b)
