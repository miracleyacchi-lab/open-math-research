"""Check penalties against the three patterns of odd-support-20270102."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'odd-support-20270102'))
from sharpen import (F, Y, L, T, weight, cap, remainder, coeff, advance,
                     keep, small_simple, small_repeated, odd_prime, multipliers)

if not __debug__:
    raise RuntimeError("Assertions required")

def repeat(p, R, C):
    # Only new-repeated-factor count 1 here, plus a share of count >=2.
    tlist = tuple(multipliers(R, L))
    rem = C - sum(F(1, t) for t in tlist)
    return (F(1, p**3) +
            (2*rem + remainder(Y, C, F(1, 400)))/(p-1)
            + sum(weight(R, t*p-1, 3) for t in tlist if odd_prime(t*p-1)))


def classify():
    states = [(24, 15, (), (7,)), (192, 105, (7,), ())]
    for j in range(4, 13):
        y = 2**j
        states = [z for s in states for z in advance(s,y//2) if keep(z,y)]
    tags = set()
    print("pattern upper_minus_gap mass_cap_margin elimination_margins (floored x10^9)")
    for a, b, U, R in states:
        tag = ''.join('1' if b % p == 0 else '*' if p in R else '-'
                      for p in (127, 1951, 3967))
        if tag not in ('-11', '*11', '*1*'):
            continue
        tags.add(tag)
        E = small_simple(U,R)+small_repeated(R)+F(2,2**18)
        C, Cm = coeff(R)
        base = min(1-F(1,Y)-2*(C-F(1,2)), 2-2*Cm)
        margin = F(1,400)*(base-remainder(Y,C,cap(Y)))-E
        assert margin > 0
        assert base - remainder(Y, C, F(1,400)) > F(1,Y)
        gap = 1-F(a,2*b)
        slack = E + F(1,2**58) + sum(F(1, q**(7 if q in (31,61) else 3))
                                         for q in R) - gap
        def cost(p):
            assert odd_prime(p) and Y < p < T and p+1 in multipliers(R,T)
            return weight(R,p,4)
        def saving(p):
            return max(F(0),cost(p)-repeat(p,R,C))
        if tag == '-11':
            tests = [saving(p) for p in (7687, 8191)]
        elif tag == '*1*':
            tests = [saving(p) for p in (7687,7873)]
        else:
            tests = [cost(7687)+sum(saving(p) for p in (7873,59581,63487,123007,253951))]
        assert all(x > slack for x in tests)
        print(tag,*(x*10**9//1 for x in [slack, margin]+[t-slack for t in tests]),flush=True)
    assert len(states) == 12 and len(tags) == 3


def valuations():
    for p in (7687,7873,59581,63487,123007,253951):
        assert odd_prime(p) and (p+1) % 61
        q = p+1
        k = 0
        while q % 31 == 0:
            q //= 31
            k += 1
        assert 1 <= k <= 3
        print("private", p, k)
    assert 7687 % 61 == 1 and odd_prime(1861) and pow(7687,31,1861) == 1860
    assert all(odd_prime(p) for p in (7802701,3901351,7,13,23))
    assert pow(3967,31,7802701) == 7802700
    assert 7802702 == 2*3901351 and 3901352 % (7*13*23) == 0
    assert odd_prime(311) and pow(61,31,311) == 310
    assert odd_prime(11971) and pow(31,7,11971) == 11970 and 11972 % 41 == 0
    for p, q, d in ((2,31,5),(2,61,60),(31,61,60),(3967,61,60),
                    (127,31,30),(127,61,30)):
        assert next(i for i in range(1,q) if pow(p,i,q)==1) == d


if __name__ == '__main__':
    classify()
    valuations()
    print('OK')
