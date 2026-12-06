"""Independent expanded-vs-recursive affine checks; integer arithmetic only."""
from itertools import product
from math import isqrt, gcd
import json

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def iterate(z,seq):
    for m in seq:z=m*z-1
    return z

counts={'nested_identities':0,'prime_nested_words':0,'prime_prefix_checks':0,'modular_permutation_checks':0,'rational_gap_checks':0}
for u,v,r,s in product((2,4,8,10,20),(2,4,8,10,20),range(2,5),range(2,5)):
    word=[u]*r+[v]; seq=word*s
    A=v*u**r
    B=v*(u**r-1)//(u-1)+1
    assert B*(u-1)==v*(u**r-1)+(u-1)
    C=B*(A**s-1)//(A-1)
    assert C*(A-1)==B*(A**s-1)
    for z in (3,7,19,37):
        assert iterate(z,seq)==A**s*z-C
        counts['nested_identities']+=1
    for p in (3,7,11,13,17,19,23,29):
        y=0
        for k in range(1,p+1):
            y=iterate(y,word)%p
            if y==0:break
        assert y==0
        counts['modular_permutation_checks']+=1
    # Only certifiably small paths, no probable-prime claims.
    if s!=2 or r!=2:continue
    for z in range(3,100,2):
        if z==5 or not prime(z):continue
        p=z;labels=[]
        for m in seq:
            p=m*p-1
            if p>10**8 or not prime(p):break
            labels.append(p)
        if len(labels)!=len(seq):continue
        counts['prime_nested_words']+=1
        events=[z,*labels[:r+1]] # first executed occurrences of all syntactic atoms
        # The second copy of the outer word adds no event.
        B0=max(events)
        assert s<z and r<z
        for q in labels[r+1:]:
            assert q<=B0*(B0+1)**len(seq)
            counts['prime_prefix_checks']+=1
for Q,D in product(range(1,31),range(1,41)):
    b=2*(8+(16*Q*D).bit_length())
    assert (2*2**(2*b)+2*2**(b//2))*Q*D < 2**(2*b+b//2)
    counts['rational_gap_checks']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
