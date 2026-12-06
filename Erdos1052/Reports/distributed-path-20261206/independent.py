"""Forward residual enumerator, independent of reverse factorization.
No third-party packages; the compared finite range has a<=8, a'< =4a.
"""
from collections import Counter
from math import gcd
import json
counts=Counter()
def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]
for a in range(1,9):
    M=2**a+1
    top=4*a
    for ap in range(a+1,top+1):
        counts['endpoint_pairs']+=len(divisors(gcd(M,2**ap+1)))
    # Iterate forward from residual 1; choose the next divisor of C.
    # Multipliers are enumerated directly; this uses no factorization of p+1.
    def go(v,C,r,p):
        for D in divisors(C):
            for h in range(1,top-v+1):
                z=2**h*r-D
                if z<=0:continue
                if z>D:break
                w=v+h
                q=2**h*(C//D)*p-1
                assert D*q==2**w+z
                assert q%2==1 and q==2**w//D+1
                for j in range(1,h):
                    assert (q+1)%2**j==0
                    assert (q+1)//2**j==2**(w-j)//D+1
                if q<=1:continue
                counts['forward_rows']+=1
                if z==1:counts['exact_integer_paths']+=1
                go(w,D,z,q)
    go(a,M,1,1)
print(json.dumps(dict(counts=counts,scope='Independent forward residual enumeration; exact integer paths, not H2'),sort_keys=True,indent=2))
