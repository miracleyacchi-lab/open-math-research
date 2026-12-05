from fractions import Fraction as Q
from itertools import combinations
from math import prod,gcd
from sympy import totient
import json
c={'mobius_factors':0,'explicit_error_bounds':0,'numerator_cancellation':0,'normalization_integer_checks':0}
# Exact quotient products with modest indices; independently derive normalized factor by integer ratio.
for b in [1,8]:
    x=2**b
    for qs in [(3,5),(5,7),(3,5,7)]:
        t=len(qs);k=2**t-1;z=Q(1,x**min(qs))
        for size in range(1,t+1):
            for J in combinations(qs,size):
                d=prod(J);D=b*int(totient(d));f=Q(1);q0=Q(1)
                for j in range(size+1):
                    for lset in combinations(J,j):
                        l=prod(lset);sign=(-1)**(size-j)
                        f*= (1+Q(1,x**l))**sign
                        q0*=Q(x**l+1)**sign
                assert q0.denominator==1 and q0/Q(2**D)==f
                L=(1+Q(1,x))**((-1)**(size+1))
                assert abs(1/(L*f)-1)<=(1+z)**k-1
                c['mobius_factors']+=1;c['explicit_error_bounds']+=1;c['normalization_integer_checks']+=1
                # Abstract charge profiles, not actual prime forests. Test the relaxed numerator budget exactly.
                for w in range(10):
                    for wc in range(w+1):
                        for hdiff in [-4,-1,0,1]:
                            R=L*Q(2)**hdiff*5**w
                            N=2**7*5**wc
                            assert R.numerator//gcd(R.numerator,N)<=2*L.numerator*5**(w-wc)
                            if size%2:assert R!=1 and R.denominator&(R.denominator-1)==0
                            else:assert gcd(R.denominator,x+1)==x+1
                            c['numerator_cancellation']+=1
print(json.dumps(c,sort_keys=True,indent=2))
