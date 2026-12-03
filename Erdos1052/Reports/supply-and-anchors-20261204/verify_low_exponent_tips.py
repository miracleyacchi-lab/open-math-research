"""Independent fixed-e search using the entire pure-five closure as mandatory data."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
from sympy import factorint
from verify_ordered_tips import prime_candidate, source_charge


@cache
def certified_prime(p):
    if p < 1000:
        return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))
    powers = factorint(p-1)
    if prod(q**v for q, v in powers.items()) != p-1:
        return False
    for q in powers:
        if not certified_prime(int(q)):
            return False
        # A full p-1 factorization and one order witness per prime divisor.
        if not any(pow(a, p-1, p) == 1 and gcd(pow(a, (p-1)//q, p)-1, p) == 1
                   for a in range(2, min(1024, p))):
            return False
    return True


def five_closure(e):
    stack = [(5**e + 1, 0)]
    sources = {}
    collision = False
    while stack:
        value, parent = stack.pop()
        parts = factorint(value)
        assert prod(q**v for q, v in parts.items()) == value
        for q, v in parts.items():
            assert certified_prime(int(q))
            if q in (2, 5):
                continue
            if v > 1 or q in sources:
                collision = True
            if q not in sources:
                sources[q] = parent
                stack.append((q+1, q))
    return collision, sources


def fixed_search(m, e, sources):
    required = set(sources)
    stats = Counter()
    hits = []
    five = Fraction(5**e + 1, 5**e)

    def visit(last, left, tips, labels, htotal, wtotal, abundance):
        stats['nodes'] += 1
        if not left:
            if required <= labels and htotal >= 11 and e == wtotal + source_charge(htotal):
                stats['eligible'] += 1
                if abundance * (2**htotal + 1) == 2**(htotal + 1):
                    hits.append(2**htotal * 5**e * prod(labels))
            return
        if abundance >= 2:
            return
        base = 2**max(11, htotal + left)
        while 2*base*abundance.denominator <= (base+1)*abundance.numerator:
            base *= 2
        gap = Fraction(2*base, base+1) / abundance
        # (1+2/(b-1))^left <= 1/(1-2*left/(b-1)) for b-1>2*left.
        cap = 1 + 2*left*gap.numerator // (gap.numerator-gap.denominator)
        missing = required - labels
        if missing:
            cap = min(cap, min(missing))
        if cap <= last:
            return
        for mask in range(1 << len(tips)):
            consumed = {q for i, q in enumerate(tips) if mask >> i & 1}
            available = tuple(q for q in tips if q not in consumed)
            J = prod(consumed)
            for w in range(e-wtotal+1):
                half = J*5**w
                if 2*half > cap+1:
                    break
                h, b = 1, 2*half-1
                while b <= cap:
                    if (b > last and b not in labels and
                        (h != 1 or w + len(consumed) != 1) and
                        all(q not in sources or sources[q] == b for q in consumed) and
                        prime_candidate(b)):
                        path = set()
                        c = b
                        while c not in labels and prime_candidate(c):
                            path.add(c)
                            length = len(path)-1
                            new_abundance = abundance*Fraction((b+1)*2**length, c)
                            if new_abundance >= 2:
                                break
                            visit(b, left-1, available+(c,), labels|path,
                                  htotal+h+length, wtotal+w, new_abundance)
                            successor = 2*c-1
                            if c in sources and sources[c] != successor:
                                break
                            c = successor
                    b, h = 2*b+1, h+1

    visit(5, m-2, (3,), {3}, 2, 0, five*Fraction(4, 3))
    return dict(stats),hits


if __name__ == '__main__':
    import sys
    first, last = map(int, sys.argv[1:])
    survivors = {}
    for exponent in range(2, 41):
        collision, sources = five_closure(exponent)
        if not collision:
            survivors[exponent] = sources
    assert sorted(survivors) == [2, 4]
    print('Collision-free e through 40', survivors, flush=True)
    for m in range(first, last+1):
        for e, sources in survivors.items():
            print(m, e, *fixed_search(m, e, sources), flush=True)
