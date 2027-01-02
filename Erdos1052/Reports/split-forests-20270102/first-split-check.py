from sympy import isprime
from math import gcd

def F(sign, n):
    return 2**(2*n) + sign*2**n + 1

def Z(sign, m):
    return 2**m + sign*2**((m+1)//2) + 1

for sign, e, r in [(1,1,7),(1,3,73),(1,9,262657),(1,27,2593),
                   (-1,4,241),(-1,8,97),(-1,12,433),(-1,16,193),(-1,24,577)]:
    assert isprime(r) and F(sign,e) % r == 0
    for v in range(1,100):
        if gcd(v,6)==1:
            assert F(sign,e*v) % F(sign,e)==0
assert (262657+1)%11==0
for sign,m in [(1,9),(-1,27)]:
    assert Z(sign,m)%25==20
for n in range(4,500):
    for sign in [-1,1]:
        for q in range(5,n+1):
            if n%q or not isprime(q):
                continue
            b=n//q
            assert F(sign,n)%F(sign,b)==0
            assert min(F(sign,b),F(sign,n)//F(sign,b))>2**(2*b-1)
print("All checks passed")
