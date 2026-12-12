from itertools import product
from math import gcd
from fractions import Fraction

counts = dict(permutations=0, state_inverse=0, localized_cycles=0, window_extensions=0, affine_returns=0, tail_bounds=0)
# independently check polynomial shift maps on small finite state spaces.
for m in range(2,10):
    for d in (1,2,3):
        for c in range(-3,4):
            if gcd(c,m)!=1: continue
            states=list(product(range(m),repeat=d))
            def Q(xs): return (sum((i+1)*x*x for i,x in enumerate(xs))+1)%m
            def T(xs): return xs[1:]+((c*xs[0]+Q(xs[1:]))%m,)
            def I(ys): return ((pow(c,-1,m)*(ys[-1]-Q(ys[:-1])))%m,)+ys[:-1]
            assert len(set(map(T,states)))==len(states)
            counts['permutations']+=1
            for x in states:
                assert I(T(x))==x and T(I(x))==x
                counts['state_inverse']+=1
# non-unimodular power-of-two coefficient: recurrence periodic after universal mod-2 transient.
for odd in (1,3,5,7,9):
    m=2*odd
    for d in (1,2):
        for c in (2,4,8,-2,-4):
            def T(x): return x[1:]+((c*x[0]+1+sum(y*y for y in x[1:]))%m,)
            for x in product(range(m),repeat=d):
                for _ in range(2**d): x=T(x)
                y=T(x); steps=1
                while y!=x and steps<=m**d:
                    y=T(y);steps+=1
                assert y==x
                counts['localized_cycles']+=1
# Partial injective maps extend to permutations; use all short words.
for m in range(2,5):
    for d in (1,2):
        S=set(product(range(m),repeat=d))
        for word in product(range(m),repeat=5):
            states=[word[i:i+d] for i in range(len(word)-d+1)]
            pairs=list(zip(states,states[1:])); f=dict(pairs); inv=dict((y,x) for x,y in pairs)
            if any(f[x]!=y or inv[y]!=x for x,y in pairs): continue
            missing=sorted(S-f.keys()); free=sorted(S-set(f.values()))
            f.update(zip(missing,free)); assert set(f)==S and set(f.values())==S
            x=states[0]
            for i,y in enumerate(states):
                assert x==y;x=f[x]
            counts['window_extensions']+=1
# affine permutations modulo prime have return within p iterations.
for p in (3,5,7,11,13,17,19,23,29,31):
    for A in range(1,p):
        for B in range(p):
            x=0
            for n in range(1,p+1):
                x=(A*x-B)%p
                if x==0:break
            assert x==0
            counts['affine_returns']+=1
# verify smooth-tail algebraic bound on finite grids of arbitrary leaves; finite checks only.
for bases in ((2,5),(2,3,5),(2,7,11)):
    vals=sorted(set(__import__('math').prod(b**h for b,h in zip(bases,hs)) for hs in product(range(8),repeat=len(bases)) if hs[0]>=1))
    for B in (4,16,64,256,1024):
        t=sum(Fraction(4,z) for z in vals if z>B+1)
        small=sum(1 for z in vals if z<=B+1)
        bound=Fraction(8*4**len(bases),int(B**0.5))
        assert t+Fraction(2*small,B-1)<=bound
        counts['tail_bounds']+=1
print(counts)
