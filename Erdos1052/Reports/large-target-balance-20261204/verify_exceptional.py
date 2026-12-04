"""Exact controls for nested affine repetitions, both truncations, and the low forest."""
from fractions import Fraction
from itertools import product
from math import gcd, prod

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "support-cuts-20261204"))
from verify_order_mass import KNOWN, factor


def atom_value(m, cutoff):
    if cutoff is None:
        return m
    v = 0
    while m % 5 == 0:
        m //= 5
        v += 1
    return 0 if v >= cutoff else m * 5**v


def maps(term, cutoff):
    tag, *parts = term
    if tag == "letter":
        m, = parts
        return m, atom_value(m, cutoff), Fraction(1)
    if tag == "concat":
        a, ac, u = maps(parts[0], cutoff)
        b, bc, v = maps(parts[1], cutoff)
        return a*b, atom_value(a*b, cutoff), bc*u+v
    body, n = parts
    m, mc, u = maps(body, cutoff)
    total = m**n
    tc = atom_value(total, cutoff)
    return total, tc, u * Fraction(tc-1, mc-1)


def flatten(x):
    tag, *parts = x
    if tag == "letter":
        return parts
    if tag == "concat":
        return flatten(parts[0]) + flatten(parts[1])
    return flatten(parts[0])*parts[1]


def affine_controls():
    total = 0
    for x,y,z in product((2,4,10,50), repeat=3):
        for n in (1,2,3,4):
            A,B,C = [("letter",m) for m in (x,y,z)]
            expr = ("rep", ("concat", ("rep", ("concat", A, B), n), C), n+1)
            exact = 7
            for m in flatten(expr):
                exact = m*exact-1
            M, mc, u = maps(expr, None)
            assert 7*mc-u == exact and 0 <= u < M
            for cutoff in (1,2,4,6):
                M, mc, u = maps(expr, cutoff)
                result = 7*mc-u
                assert result.denominator % 2 and 2*result != 1
                # This finite cutoff need not be closed under products,
                # but odd localization holds anyway.
                total += 1
    # For M retained but M**n cut, the truncated value really is nonintegral.
    assert maps(("rep", ("letter",10),4),4)[2] == Fraction(-1,9)
    return total


def period_checks():
    total = 0
    for p in (3,7,11,13,17,19,23,29,31):
        for word in product((2,4,8,10,20,50), repeat=3):
            A,_,u = maps(("concat",("letter",word[0]),
                                 ("concat",("letter",word[1]),("letter",word[2]))), None)
            assert gcd(A,p)==1
            zmod=0
            for k in range(1,p+1):
                zmod=(A*zmod-int(u))%p
                if zmod==0:
                    break
            else:
                raise ArithmeticError((p,word))
            # After a positive number of repeats the true label has grown,
            # hence the return modulo p cannot occur at a prime endpoint.
            assert A**k*p-int(u)*(A**k-1)//(A-1) > p
            total += 1
    return total


def controls():
    for n,max_exp in zip(KNOWN,(1,2,2,6,18)):
        e=factor(n)
        assert max(e.values()) == max_exp
        assert prod(p**t+1 for p,t in e.items()) == 2*n
        print("known",n,"maximum exponent",max_exp)
    for s in range(1,401,2):
        A=2**s
        B=2**((s+1)//2)
        assert (A+1+B)*(A+1-B) == A*A+1
    # Crude but genuinely certified numeric bounds for the first two sizes.
    # Syntax of size 2 permits at most two ordinary vertices (a word power
    # needs a literal, power operation and its lower terminal).
    for K,j,top in [(1,11,Fraction(4,3)),(2,13,Fraction(4,3)*Fraction(8,7))]:
        D=Fraction(2*(j+1)**2+8*j+13,2**j)
        upper=Fraction(6,5)*(1+Fraction(1,2**(2**j)))*top/(1-D)
        assert upper<2
        print("effective sufficient B",K,2**j)
    print("signed half product controls",200)
    print("nested syntax odd denominator tests",affine_controls())
    print("periodic prime obstruction tests",period_checks())


if __name__ == "__main__":
    controls()
