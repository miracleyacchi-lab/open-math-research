"""Modular certificate of the common two-term upper bound for all exponents."""
from math import gcd,prod,isqrt
from fractions import Fraction as F
if not __debug__:raise RuntimeError("assertions required")
D=1527226773334104255
u=1424944319438636399
groups=[(7,31,61),(19,37,43,127,883,2269)]
def divides(p,j):return pow(u,2**j,p)==p-3
assert D==15*prod(p for row in groups for p in row)
assert u%15==14 and gcd(u,D)==1
for group in groups:
    for p in group:
        assert all(p%d for d in range(2,isqrt(p)+1))
        assert pow(u,2**12,p)==u%p
for j in range(12):
    v=[[p for p in group if divides(p,j)] for group in groups]
    assert all(v)
    print(j,*v)
print('class',u,'mod',D)
# Rational checks of the two elementary logarithm bounds.
a=2*sum(F(1,(2*i+1)*3**(2*i+1)) for i in range(8))
assert F(69,100)<a and a+F(2,3**17)*F(9,8)<F(694,1000)
print('0.69 < log(2) < 0.694')
