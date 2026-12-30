"""A finite pool of moduli for short terminal components. No imports beyond Python."""
from math import isqrt, prod
assert __debug__
period=180
bad=111
limit=85411
pool=[]
for p in range(5,limit+1,2):
    if any(p%d==0 for d in range(3,isqrt(p)+1,2)):
        continue
    if pow(-3,2**period,p)==p-3:
        pool.append(p)
        # Test all possible assignments, including class zero.
        z=p-3
        for i in range(1,period+1):
            z=z*z%p
            assert pow(z,2**(period-i),p)==p-3
assert len(pool)==period+bad and len(set(pool))==len(pool)
print('period',period,'possible exclusions',bad,'pool',len(pool),'largest',max(pool))
print('pool',*pool)
# A concrete test at h=1. Remove the first 111 primes in the pool.
moduli=pool[bad:]
values=[pow(-3,2**(period-i),p) for i,p in enumerate(moduli)]
moduli.extend((3,8))
values.extend((2,7))
N=prod(moduli)
u=sum(y*(N//p)*pow(N//p,-1,p) for p,y in zip(moduli,values))%N
assert all(u%p==y for p,y in zip(moduli,values))
for b in range(1,4*period+1):
    p=moduli[b%period]
    assert pow(u,2**b,p)==p-3
print('example CRT removing the first 111 moduli, modulus digits',len(str(N)))
print('checked residue classes',period,'all assignments',period*len(pool))
