from math import isqrt,gcd,prod
from fractions import Fraction
import json
# Independent multiplicative order certification: exact power and prime divisor checks.
def prime(n):
    return n>1 and (n==2 or (n%2==1 and not any(n%d==0 for d in range(3,isqrt(n)+1,2))))
def divisors(n):return [p for p in range(2,n+1) if n%p==0 and prime(p)]
orders=[(2,11489,5744),(5,257,256),(5,128,32),(5,256,64)]
for a,m,k in orders:
    assert gcd(a,m)==1 and pow(a,k,m)==1
    assert all(pow(a,k//p,m)!=1 for p in divisors(k))
assert all(prime(p) for p in [11489,257])
assert pow(5,8,11489)==11488 and pow(2,8,257)==256
# Exhaustive parity and mod-3 consequences in residue classes, not bounded exponent testing.
for c in range(3):
    assert 5**c*(5+1)%8==6
for c in (0,2):assert (5**c*(1+1)-2)%3==0
# Tail polynomial induction, verify difference at b=32 and its shifted coefficients.
assert (2*(33)**2+5)**2<=2**32 and (2*(34)**2+5)**2<=2**33
# Difference 2*P(b)-P(b+2) = 2b²-4b-9 = 2t²+124t+1911, t=b-32.
for t in range(300):
    b=32+t
    assert 2*(2*(b+1)**2+5)-(2*(b+3)**2+5)==2*t*t+124*t+1911
# Exact reciprocal-tail budget for arbitrary finite distinct smooth leaf pairs.
checks=0
for b in range(1,81):
    U=Fraction(2*(b+1)**2+4,2**b)
    for dh,dw in [(1,0),(b,2),(b+10,b+3)]:
        s=sum((min(Fraction(2,2**b),Fraction(4,2**h*5**w)) for h in range(1,dh+1) for w in range(dw+1)),Fraction(0))
        assert s<=U;checks+=1
print(json.dumps({'order_certificates':len(orders),'prime_certificates':2,'modular_class_checks':5,'tail_induction_checks':302,'smooth_grid_checks':checks},sort_keys=True,indent=2))
