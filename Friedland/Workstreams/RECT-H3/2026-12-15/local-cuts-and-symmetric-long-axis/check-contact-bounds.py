#!/usr/bin/env python3
from fractions import Fraction as F
from math import factorial
f=lambda s:F(str(s))
assert f(.30)*f(.39)**2-f(.4)/20>f(.025)
assert f(2.535)/128<f(.025)
assert f(1.8)-f(.288)>2*f(.288)
assert F(25,128*4)/f(1.003)>f(.048)
assert f(.999)/f(1.25)-f(2.85)/25>f(.684)
assert f(.024)*f(.048)*1000>1
assert 10*f(1.25)*f(1.003)/f(.9975)<f(12.58)<f(.66)*25
assert F(30**9,factorial(9))>F(1000**3)*2/75
assert f(.99)*(5*4//2-1)-f(1.2)>f(6.1)+F(5,200)
assert F(4,5)*F(7,4)<F(3,2)
assert F(101,100)*F(11,5)*F(3,4)+F(10,7)<f(3.96)
assert F(101,100)*F(3,4)+F(11,5)*F(10,7)<f(3.96)
assert 4*F(199,200)**2>f(3.96)
print("PASS: 13 exact rational comparisons for contact obstruction arguments.")
