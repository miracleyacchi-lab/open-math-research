"""Exact calculations for multi-root interpolation and a zeroed top coefficient."""
from fractions import Fraction
from math import prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'support-cuts-20261204'))
from verify_order_mass import KNOWN, factor


def poly_mul(p,q):
    result = [Fraction(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            result[i+j] += a*b
    return result


def eval_at(p,x):
    result = 0
    for a in reversed(p):
        result = result*x+a
    return result


def recover(samples, values, top):
    vanish=[Fraction(1)]
    for x in samples:
        vanish=poly_mul(vanish,[-x,1])
    result=[v*top for v in vanish]
    for x,y in zip(samples,values):
        basis=[Fraction(1)]
        for other in samples:
            if x!=other:
                basis=poly_mul(basis,[-other,1])
        scale=y/eval_at(basis,x)
        for i,t in enumerate(basis):
            result[i]+=scale*t
    return result


def v2(z):
    return (abs(z)&-abs(z)).bit_length()-1


def test(k,seed):
    samples=[2*i for i in range(k)]
    tags=[2*(i+seed)+7 for i in range(k)]
    displacements=[2*i+1 for i in range(k)]
    mult=[2**(1+(i+seed)%4)*5**((i*seed+1)%5) for i in range(k)]
    A=prod(tags)
    Y=[Fraction(d*m,t) for d,m,t in zip(displacements,mult,tags)]
    p=[Fraction(1)]
    for u in Y:
        p=poly_mul(p,[1,u])
    values=[Fraction(prod(t+x*d*m for t,d,m in zip(tags,displacements,mult)), A)
            for x in samples]
    assert recover(samples,values,prod(Y)) == p
    truncated=recover(samples,values,Fraction(0))
    assert truncated[0]==1 and truncated[-1]==0
    for x,value in zip(samples,values):
        assert eval_at(truncated,x)==value
    for i,c in enumerate(truncated):
        assert not c or v2(c.numerator)-v2(c.denominator)>=i
    # Independent permutation norm at k=2, with asymmetric evaluation.
    if k==2:
        try_coeffs = (Fraction(3,5),Fraction(-1,3))
        u,v=try_coeffs
        ss=truncated[1]
        zz=(2*A*(1+u*ss)-1)*(2*A*(1+v*ss)-1)
        assert zz.numerator%2==1 and zz.denominator%2==1


if __name__=='__main__':
    for number in KNOWN:
        assert prod(b**t+1 for b,t in factor(number).items()) == 2*number
    for k in range(1,9):
        for seed in range(1,26):
            test(k,seed)
    print('five known full identities; 200 interpolations with 1..8 types and two-adic specialization tests passed')
