from math import gcd,lcm,prod,isqrt
from itertools import product,combinations
from functools import lru_cache

def order(r,q):
    return next(i for i in range(1,q) if pow(r,i,q)==1)
@lru_cache(None)
def cy(s,x):
    n=x**s+1
    for d in range(1,s):
        if s%d==0:
            n,t=divmod(n,cy(d,x));assert t==0
    return n
nc=0
for r,b,s,q in product([2,3,5,7],[1,2,4],[1,3,5,7,9,15],[3,5,7,11,13]):
    if s%q==0:continue
    x=r**b
    assert cy(s,x)*cy(s*q,x)==cy(s,x**q)
    v=x**(q*sum(gcd(i,s)==1 for i in range(1,s+1)))
    assert abs(cy(s,x**q)-v)*x**q<=4*v
    nc+=1
qs=[7,11,17,37,41,43,53]
local={q:(lcm(2,order(5,q)),next((w for w in range(1,lcm(2,order(5,q)),2) if 2*pow(5,w,q)%q==1),None)) for q in qs}
assert local[37]==(36,25) and local[43]==(42,9)
ns=0
for k in range(len(qs)+1):
    for ss in combinations(qs,k):
        feasible=all(local[q][1] is not None for q in ss) and all((local[q][1]-local[r][1])%gcd(local[q][0],local[r][0])==0 for q,r in combinations(ss,2))
        m=lcm(2,*(local[q][0] for q in ss))
        brute=any(all(2*pow(5,w,q)%q==1 for q in ss) for w in range(1,m,2))
        assert feasible==brute;ns+=1
print(nc,ns,'PASS')
