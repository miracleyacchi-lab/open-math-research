"""Check the unrestricted tip identity on each known solution."""
from math import isqrt, prod


def factors(n):
    counts = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            counts[p] = counts.get(p, 0)+1
            n //= p
        p += 1 if p == 2 else 2
    if n != 1:
        counts[n] = counts.get(n, 0)+1
    return counts


def prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))


def check(n):
    blocks = factors(n)
    assert prod(p**v+1 for p,v in blocks.items()) == 2*n
    a = blocks.pop(2)
    repeated = {b for b,v in blocks.items() if v > 1}
    anchors = {b for b,v in blocks.items()
               if v > 1 or (b+1)//2 == 2 or not prime((b+1)//2)}
    isolated = sum(2*b-1 not in blocks or blocks[2*b-1] != 1 for b in repeated)
    def outside(x):
        return sum(v for p,v in factors(x).items() if p != 2 and p not in repeated)
    binary = outside(2**a+1)
    odd = sum(outside(b**blocks[b]+1) for b in anchors)
    assert len(anchors) == isolated+binary+odd
    return n,len(anchors),isolated,binary,odd


if __name__ == '__main__':
    for n in [6,60,90,87360,146361946186458562560000]:
        print(*check(n))
