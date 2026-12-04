"""Exact finite small-prime excess for all independent admissible band adjustments."""
from csv import DictWriter
from itertools import product
from math import isqrt, prod
from pathlib import Path
from sys import argv

R = (3, 5, 7, 11)


def prime_flags(bound):
    flags = bytearray([1]) * (bound + 1)
    flags[:2] = bytes(2)
    for d in range(2, isqrt(bound) + 1):
        if flags[d]:
            flags[d*d::d] = bytes((bound - d*d)//d + 1)
    return flags


def val(n, r):
    count = 0
    while n % r == 0:
        count += 1
        n //= r
    return count


def binary_val(a, r):
    modulus = r
    while pow(2, a, modulus) == modulus-1:
        modulus *= r
    return val(modulus, r)-1


def block(p, t):
    n = p**t + 1
    return [val(n, 2)] + [val(n, r) - t*(p == r) for r in R]


def exact_sample(bound, cutoff):
    flags = prime_flags(bound)
    primes = [p for p in range(3, bound+1, 2) if flags[p]]
    fixed = [0]*5
    tail = [0]*4
    switches = []
    anchors = 0
    scale = 2**96
    upper_product = scale
    for p in primes:
        u, t = p, 1
        while u*p <= cutoff:
            u, t = u*p, t+1
        base = block(p, t)
        fixed = [x+y for x,y in zip(fixed, base)]
        anchors += int(t>1 or (p+1)//2 == 2 or not flags[(p+1)//2])
        if p*p > 2*bound:
            assert t == 1
            for i,r in enumerate(R):
                tail[i] += val(p+1, r)
        if t >= 3 and 3*u <= bound <= 4*u:
            adjusted = block(p, t-1)
            switches.append([x-y for x,y in zip(adjusted, base)])
            u //= p
        upper_product = (upper_product*(u+1) + u-1)//u
    # Outward-rounded product when all allowed powers are lowered, upper bound
    # at every subset.  The binary correction is at most 1+2^-64.
    assert len(primes)-1 >= 64
    assert upper_product*(2**64+1) < 2*scale*2**64
    floor = sum(max(0,n-val_upper(2*bound, r)) for n,r in zip(tail, R))
    minimizer = None
    variants = 0
    for selected in product((False,True), repeat=len(switches)):
        current = fixed.copy()
        for active, delta in zip(selected, switches):
            if active:
                current = [x+y for x,y in zip(current, delta)]
        a = current[0]-1
        excess = tuple(max(0,n+binary_val(a,r)) for n,r in zip(current[1:],R))
        assert sum(excess) >= floor
        record = sum(excess), excess, a
        if minimizer is None or record < minimizer:
            minimizer = record
        variants += 1
    total, excess, a = minimizer
    return dict(B=bound,X=cutoff,m=anchors,variants=variants,a_witness=a,
                E3=excess[0],E5=excess[1],E7=excess[2],E11=excess[3],
                minimum=total,mandatory_tail_floor=floor)


def val_upper(n, r):
    t, u = 0, 1
    while u*r <= n:
        t, u = t+1, u*r
    return t


def known_controls():
    for n,m in ((6,1),(60,1),(90,1),(87360,2),(146361946186458562560000,7)):
        rem = n
        factors = {}
        d = 2
        while d*d <= rem:
            if rem%d == 0:
                factors[d] = val(rem,d)
                rem //= d**factors[d]
            d += 1
        if rem>1:
            factors[rem] = 1
        assert prod(p**t+1 for p,t in factors.items()) == 2*n
        assert sum(val(p**t+1,2) for p,t in factors.items()) == factors[2]+1
        for r in R:
            assert sum(val(p**t+1,r) for p,t in factors.items()) == factors.get(r,0)
            assert val(2**factors[2]+1,r) == binary_val(factors[2],r)
        flags = prime_flags(max(factors))
        assert sum(t>1 or (p+1)//2 == 2 or not flags[(p+1)//2]
                   for p,t in factors.items() if p!=2) == m


if __name__ == '__main__':
    known_controls()
    assert sum(binary_val(1122,r) for r in R) == 1
    samples = ((10000,14641),(40000,51529),(100000,120409),
               (300000,599999),(1000000,1999999),(5000000,9999999))
    rows = [exact_sample(b,x) for b,x in samples]
    import io
    output = io.StringIO()
    csv = DictWriter(output, fieldnames=rows[0],lineterminator='\n')
    csv.writeheader()
    csv.writerows(rows)
    text = output.getvalue()
    data = Path(__file__).with_name('mesh_capacities.csv')
    if '--emit' in argv:
        data.write_text(text)
    else:
        assert text == data.read_text()
    print(text,end='')
    print('five known zero-excess and anchor controls passed')
