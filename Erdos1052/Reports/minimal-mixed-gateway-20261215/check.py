from fractions import Fraction as F
from math import prod,isqrt
def prime(n): return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
ms=[2**h-1 for h in range(2,18) if prime(2**h-1)]
assert ms==[3,7,31,127,8191,131071]
assert 5**21<2**50<5**22
P=prod(ms); Q=sum(P//l for l in ms)
P5=prod(ms[1:]); Q5=sum(P5//l for l in ms[1:])
C=2**38;B=2**50;delta=F(1,2**35)
assert (10-F(2,P))*Q>C and (10-F(2,P5))*Q5>C
for h,d in [(11,23),(23,47),(29,233),(37,223)]: assert 1<d<2**h-1 and (2**h-1)%d==0
bound=2*(F(1,2**37)+F(1,5**41)+F(42,25*C)+F(173,2*(B-2)))
anchor=bound+2*F(3,14)*F(8,3*2**41)
assert anchor<delta
assert 2*(F(1,2**37)+F(1,2**38)+F(42,25)/((6-F(2,P))*Q))<delta
print(P,Q,P5,Q5,float(bound/delta),float(anchor/delta),'PASS')
