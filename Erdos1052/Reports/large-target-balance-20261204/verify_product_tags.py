"""Check exact packet norms, hypergraph elimination and the odd block invariant."""
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'support-cuts-20261204'))
from verify_order_mass import KNOWN, factor


def word(seq):
    m, u = 1, 0
    for x in seq:
        m, u = m*x, x*u+1
    return m, u


def packet_controls():
    n = 0
    for x,y in product((2,4,10,20), repeat=2):
        m1,u1 = word([x,2])
        m2,u2 = word([y,4])
        t1, t2 = 7*m1-u1,13*m2-u2
        for d1,d2 in ((2,4),(-2,4),(4,-6)):
            a = t1*t2
            b = (t1+d1*m1)*(t2+d2*m2)
            xx, yy = d2*m2*t1, d1*m1*t2
            assert xx+yy == b-a-d1*d2*m1*m2
            assert xx*yy == d1*d2*m1*m2*a
            for f1,f2 in ((2,6),(-2,2),(3,0),(0,1)):
                al,be = Fraction(f2,d2),Fraction(f1,d1)
                v = (t1+f1*m1)*(t2+f2*m2)
                z = a + f1*f2*m1*m2
                assert z+al*xx+be*yy == v
                # Symmetric norm of 2F-1-Y, from sum and product of X,Y.
                for presence1,presence2 in product((0,1), repeat=2):
                    m = presence1*presence2*m1*m2
                    ss = b-a-d1*d2*m
                    pp = d1*d2*m*a
                    z0 = 2*(a+f1*f2*m)-1
                    norm = (z0+2*be*ss)*(z0+2*al*ss)+4*(al-be)**2*pp
                    if m == 0:
                        assert norm == (2*(a+al*(b-a))-1)*(2*(a+be*(b-a))-1)
                    else:
                        assert norm == (2*v-1)*(z0+2*(al*yy+be*xx))
                    # 1+3 split: when t1 is calibrated, every specialization
                    # of the other t1 shift is an odd coefficient. The
                    # quadratic constant term remains a 2-adic unit.
                    lead = t1+d1*presence1*m1
                    source = (t1+d1*m1)*t2*(t2+d2*m2)
                    rhs = Fraction(source,lead)
                    assert rhs.denominator%2 == rhs.numerator%2 == 1
                    n += 1
    return n


def repeat_tests():
    for seq in ((2,), (10,4), (4,2,20)):
        m,u = word(seq)
        for k in range(1,13):
            assert word(seq*k) == (m**k,u*(m**k-1)//(m-1))
    for mul in product((2,4,10),repeat=5):
        terms = [prod(c) for c in product(*[(m,-1) for m in mul])]
        assert sum(terms) == prod(m-1 for m in mul)
        assert sum(t%2 for t in terms) == 1
    # Exhaust every sublist of the sparse (true) Wall source equality.
    terms = [2*512, -2*128, -2*64,-2*8,2, -1, -625]
    assert sum(terms) == 0
    for mask in product((0,1), repeat=len(terms)):
        chosen = [t for t,flag in zip(terms,mask) if flag]
        if sum(chosen) == 0:
            assert (-1 in chosen) == (-625 in chosen)


def main():
    for n in KNOWN:
        pe=factor(n)
        assert prod(p**t+1 for p,t in pe.items()) == 2*n
        print('known',n,pe)
    # Genuine monochromatic quadratic packet (the identity word at two
    # distinct tips) 37*109=4033 in the Wall cyclotomic factor.
    assert 2**18+1 == 5*13*37*109 and 5**4+1 == 2*313
    assert (37+0)*(37+72) == 4033
    print('symbolic arithmetic checks and all four high/low masks',packet_controls())
    repeat_tests()
    print('repeat offset, parity, Wall source, quadratic and mixed packet checks passed')


if __name__ == '__main__':
    main()
