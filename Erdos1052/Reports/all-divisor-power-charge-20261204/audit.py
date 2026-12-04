from fractions import Fraction as F
from itertools import product
from math import prod, gcd
from random import Random
import json

# All computations use integers and exact rational numbers.
P=(3,5,7,11)
counts=dict(small_group_partitions=0,large_group_counts=0,cyclotomic_identities=0,normalization_bounds=0,elementary_gaps=0,transfer_inequalities=0,threshold_checks=0)
for exps in product(range(5), repeat=len(P)):
    vectors=list(product(*(range(e+1) for e in exps)))
    t=len(vectors)
    active=[i for i,e in enumerate(exps) if e]
    for b in (1,2,4):
        for L in (2,3,4,5,6,8,12,16,20):
            if active and P[active[-1]]>=L:
                i=active[-1]; seen=set(); ng=0
                for v in vectors:
                    if v[i]==1: continue
                    g=[v]
                    if v[i]==0:
                        g.append(v[:i]+(1,)+v[i+1:])
                        m=b*P[i]*prod(p**max(e-1,0) for p,e in zip(P,v))
                    else:
                        m=b*prod(p**max(e-1,0) for p,e in zip(P,v))
                    assert m>=L and not seen.intersection(g)
                    seen.update(g); ng+=1
                assert len(seen)==t and 2*ng>=t
            else:
                low=sum(b*prod(p**max(e-1,0) for p,e in zip(P,v))<L for v in vectors)
                assert low<=(L-1)*2**len(active)
                if L>=16 and 2**L<=t: assert 2*low<=t
            counts['small_group_partitions']+=1

# Large divisor counts by a separate multiplicity-count implementation.
rng=Random(1052)
primes=(3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67)
for _ in range(6000):
    r=rng.randrange(1,len(primes)+1)
    exps=[rng.randrange(1,101) for _ in range(r)]
    t=prod(e+1 for e in exps); L=t.bit_length()-1
    if L<16: continue
    b=2**rng.randrange(0,8)
    if primes[r-1]>=L:
        ng=exps[-1]*prod(e+1 for e in exps[:-1]); assert 2*ng>=t
    else:
        low=0
        for m in range(1,L):
            if m%b: continue
            k=m//b; ways=1
            for p,e in zip(primes,exps):
                j=0
                while k%p==0: k//=p; j+=1
                if j==0: ways*=2
                elif j>=e: ways=0
            if k==1: low+=ways
        assert low<=(L-1)*2**r and 2*low<=t
    counts['large_group_counts']+=1

# Construct odd-index cyclotomic values by exact division, not Mobius formula.
def phi2d(x,d):
    tab={}
    for k in range(1,d+1,2):
        if d%k==0:
            den=prod(v for j,v in tab.items() if k%j==0)
            a,r=divmod(x**k+1,den); assert r==0
            tab[k]=a
    return tab[d]
def rad(d):
    k=d; R=1; p=2
    while p*p<=k:
        if k%p==0:
            R*=p
            while k%p==0:k//=p
        p+=1
    return R*k
for ell,b,d in product((3,5,7,11),(1,2,4),range(1,36,2)):
    Q=phi2d(ell**b,d)
    deg=sum(gcd(i,d)==1 for i in range(1,d+1)); m=b*d//rad(d)
    f=F(Q,ell**(b*deg))
    assert Q>1 and F(5,8)<=f<=F(8,5) and abs(f-1)<F(2,ell**m)
    counts['normalization_bounds']+=1
    for q in (3,5,7,11):
        if d%q: 
            assert Q*phi2d(ell**b,d*q)==phi2d(ell**(b*q),d)
            counts['cyclotomic_identities']+=1
for ell in (3,5,7,11,101):
    for c in range(1,61):
        for z in range(-2,c+3):
            T=F(2**c)*F(ell)**(-z)
            if F(5,8)<=T<F(16,5):
                assert 0<=z<=c and T!=1 and abs(T-1)>F(1,2**(c+1))
                counts['elementary_gaps']+=1
for w in range(1,31):
    g=F(1,2**(w+1))
    for j,k in product(range(-8,9),repeat=2):
        T=1+j*g/4; f=1+k*g/32
        if abs(T-1)>=g and T>=f:
            assert abs(f-1)<=g/4 and T>1 and T/f-1>g/2
            counts['transfer_inequalities']+=1
for L in range(16,1001):
    assert 4*L*L<=2**L
    w=L-5; assert 16*2**(w+1)==2**L
    counts['threshold_checks']+=1
# Conservative explicit two-log Matveev constant; sqrt(512)<23.
assert 7*30**5*23*2<5*2**32
for K in (4,5,16,32,100):
    for w in range(1,101):
        t=(8*w)**K
        assert t>=16*(4*w)**K and t>=8**K
        counts['threshold_checks']+=1
print(json.dumps(counts,sort_keys=True))
