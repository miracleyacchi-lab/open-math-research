from math import isqrt, gcd
from itertools import product
rows = [(0,41,83),(0,43,1549),(0,47,2069),(0,53,107),(1,41,193357),(1,43,173),(1,47,5077),(1,61,733),(2,41,2953),(2,43,18233),(2,47,90617),(2,59,1889)]
def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))
checks=0
for t,r,p in rows:
    G=2**t
    assert prime(r) and prime(p) and p>2*G*r
    assert pow(5,G*r,p)==p-1 and pow(5,G,p)!=p-1
    # Exact order by the only possible prime divisors 2,r of 2*G*r.
    assert pow(5,2*G*r,p)==1 and pow(5,G*r,p)!=1 and pow(5,2*G,p)!=1
    for j in range(1,4):
        for k in (1,3,5,7,11):
            assert pow(5,G*r*(p**j)*k,p**(j+1))==p**(j+1)-1
            checks+=1
for t in range(3):
    pairs=[(r,p) for s,r,p in rows if s==t]
    assert len({x for pair in pairs for x in pair})==2*len(pairs)
    for bits in product((0,1),repeat=8):
        holes=bits.count(0)
        repeated=sum(bits[2*i]*bits[2*i+1] for i in range(4))
        assert holes+repeated>=4
        checks+=1
print(f'primitive witness pairs={len(rows)}; arithmetic and matching checks={checks}; PASS')
