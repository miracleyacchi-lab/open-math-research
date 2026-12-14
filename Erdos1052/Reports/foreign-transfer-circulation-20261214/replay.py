from fractions import Fraction as F
from math import gcd,prod
from itertools import product
from functools import lru_cache
import json
D=lambda d:[i for i in range(1,d+1) if d%i==0]
def primes(d):
    return [p for p in D(d)[1:] if len(D(p))==2]
def phi(d):return sum(gcd(i,d)==1 for i in range(1,d+1))
@lru_cache(None)
def Q(x,d):
    a=x**d+1
    for v in D(d)[:-1]:a,r=divmod(a,Q(x,v));assert r==0
    return a
n=m=o=0
for beta,b,d in product([3,5,7,11,13,17,19,31],[1,2,4],range(1,80,2)):
    ps=primes(d);R=prod(ps);t=b*d//R;x=F(1,beta**t);f=F(Q(beta**b,d),beta**(b*phi(d)));assert F(1,2)<f<F(3,2) and (f>1)==(len(ps)%2==0);n+=1
    ri=1
    for i,q in enumerate(ps):
        z=Q(beta**t,ri);g=F(z,beta**(t*phi(ri)));eps=(-1)**(len(ps)-i);assert (beta**(t*ri)+1)%z==0 and d%(d//R*ri)==0 and d//R*ri<d
        assert abs(f/g**eps-1)<16*x**q and (not i or z%2==1);m+=1
        if i==0 and len(ps)%2==0:
            assert g/f-1>=x**q/3 and beta**(t*(phi(R)-1-q))>12;o+=1
        ri*=q
print(json.dumps(dict(packets=n,prefixes=m,single_vertex_obstructions=o),sort_keys=True))
