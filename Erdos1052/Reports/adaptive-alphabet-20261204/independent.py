#!/usr/bin/env python3
"""Independent integer-only checks for the local graph and cutoff inequalities."""
from itertools import product
from math import isqrt, prod

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

# Exhaust all words through length 12 instead of using the reachable-state BFS.
words=0; valid=0; max_blocks=0
for r0 in (1,2,3,4):
    for length in range(13):
        for word in product((2,3),repeat=length):
            words+=1;r=r0
            for m in word:
                r=(m*r-1)%5
                if r not in (1,2,3):break
            else:
                valid+=1
                blocks=(1+sum(x!=y for x,y in zip(word,word[1:]))) if word else 0
                assert blocks<=5;max_blocks=max(max_blocks,blocks)
assert max_blocks==5
# Closed-form affine iterates, independent of the recurrence orbit test.
periods=0;max_period=0
for p in range(3,1000,2):
    if not prime(p):continue
    for h in range(1,32,2):
        m=2**h
        if (m-1)%p==0:period=p
        else:
            period=next(k for k in range(1,p) if pow(m,k,p)==1)
        assert period<=p
        # T^k(0)=-(1+m+...+m^(k-1)); test without division mod p.
        assert (pow(m,period,p*(m-1))-1)//(m-1)%p==0
        periods+=1;max_period=max(max_period,period)
# Reproduce every tail case by positive integer cross multiplication.
counts=0
for p in range(3,50,2):
    for length in range(5):
        for ms in product((2,4,8),repeat=length):
            path=[p]
            for m in ms:path.append(m*path[-1]-1)
            for n in (1,2,3,7,19,49):
                s=[q for q in path if q>n]
                if s:
                    A=prod(q+1 for q in s);B=prod(s)
                    assert A*(s[0]-1)<B*(s[0]+1)
                    assert n*(s[0]+1)<=(n+2)*(s[0]-1)
                counts+=1
cutoff=0
for L,D,Q in product(range(1,20),range(1,35),(1,2,5,16,125,1009)):
    assert (8*L+6)*D*Q<64*L*D*Q
    cutoff+=1
print('INDEPENDENT_PASS',dict(words=words,valid_words=valid,max_blocks=max_blocks,period_checks=periods,max_period=max_period,tail_checks=counts,cutoff_checks=cutoff))
