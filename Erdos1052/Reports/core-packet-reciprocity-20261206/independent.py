from fractions import Fraction as F
from math import prod
from itertools import combinations
from collections import Counter
import json
C=Counter()
# Independent integer construction: normalized cyclotomic factors via dividing all lower divisors of x^d+1.
def ds(n): return [d for d in range(1,n+1) if n%d==0]
def cyclo(x,n):
    assert n%2
    prev={}
    for d in ds(n):
        z=x**d+1; v=prod(prev[e] for e in prev if d%e==0)
        assert z%v==0
        prev[d]=z//v
    return prev[n]
def ph(n):return sum(__import__('math').gcd(k,n)==1 for k in range(1,n+1))
for x in (2,4,5,16,25):
    for u in (1,3,5,9,15,21):
        for t in (1,2,3):
            for qs in combinations([q for q in (3,5,7,11) if u%q],t):
                if u*prod(qs)>2000:continue
                for d in ds(u):
                    B=cyclo(x,d); p=x**ph(d)
                    for l in range(1,t+1):
                        for J in combinations(qs,l):
                            j=d*prod(J); A=cyclo(x,j);r=x**ph(j)
                            N,D=(r*p,A*B) if l%2 else (r*B,A*p)
                            assert abs(N-D)*x**min(qs)<=2*D
                            assert 5*r<=9*A and 5*A<=9*r
                            C['integer_packet_checks']+=1
# Sharp finite rational boundary comparisons of the analytic error helper.
for den in range(8,90):
    for n in range(0,den//8+1):
        z=F(n,den)
        for s in (F(0),z,4*z/3):
            assert s<1 and s<=2*z*(1-s)
            C['tail_bound_checks']+=1
print(json.dumps(dict(C),sort_keys=True,indent=2))
