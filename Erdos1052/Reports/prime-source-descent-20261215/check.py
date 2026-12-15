from math import isqrt, prod, gcd

def trialprime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

p = (2**127+1)//3
assert p == 56713727820156410577229101238628035243
fac = {2:1,3:2,7:2,19:1,43:1,73:1,127:1,337:1,5419:1,92737:1,649657:1,77158673929:1}
assert prod(q**k for q,k in fac.items()) == p-1
assert all(trialprime(q) for q in fac)
assert pow(3,p-1,p) == 1
assert all(gcd(pow(3,(p-1)//q,p)-1,p) == 1 for q in fac)
assert (p+1)%11 == 0 and (11+1)%3 == 0
for q, k in ((7,3),(31,5),(23,11),(47,23),(127,7)):
    assert trialprime(q) and trialprime(k)
    assert pow(2,k,q)==1
# Additional small certificate: 233|odd a implies a compulsory
# ordinary 467 root whose row contains 3^2. 29|t implies
# 233|(2^t-1). Hence 29|t is also forbidden for prime source.
assert trialprime(233) and trialprime(467)
assert pow(2,233,467)==466
assert 468 % 9 == 0
assert pow(2,29,233)==1
print("PASS: Lucas certificate, collisions, index-order tests")
