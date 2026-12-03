#!/usr/bin/env python3
"""Exact, deterministic regression checks. No test is an all-integer proof."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod, isqrt
from collections import Counter
import json, random

counts=Counter()

def subsets(xs):
    return (c for k in range(len(xs)+1) for c in combinations(xs,k))

def abw(ps,d):
    x=F(1,2**d)
    odd=F(1); even=F(1)
    for S in subsets(ps):
        if not S: continue
        if len(S)%2: odd*=1+x**prod(S)
        else: even*=1+x**prod(S)
    W=(1+x)*even/odd
    S3=x**3/(1-x*x)
    assert 1<odd/even<=1/(1-S3)
    assert 1+x-x**3/(1-x)<=W<1+x<=F(3,2)
    if d>=2:
        assert W>=1+F(11,12)*x>1+F(4,5)*x>=1/(1-F(2,3)*x)
    else: assert W>=F(5,4)>F(12,11)
    R=W if len(ps)%2==0 else 1/W
    assert F(1,2)<R<2 and (R>1)==(len(ps)%2==0)
    pure=2/R if len(ps)%2==0 else 1/R
    assert 1<pure<2
    if len(ps)%2==0:
        assert pure>2/(1+x)
        if d>=2: assert pure>F(8,5) and F(4,3)*pure>2
    counts['normalized_ratio_controls']+=1
    return R

# Independently compute C_v from actual integer values by removing all proper divisor factors.
# Compare to subset Moebius formula for every v>1 in this range.
for b in [1,2,4,8]:
    vals={}
    for v in range(1,322,2):
        div=[f for f in range(1,v,2) if v%f==0]
        denom=prod(vals[f] for f in div)
        C,rem=divmod(2**(b*v)+1,denom)
        assert rem==0 and C>1
        vals[v]=C
        assert prod(vals[f] for f in div+[v])==2**(b*v)+1
        counts['integer_cyclotomic_factorizations']+=1
        if v==1: continue
        ps=tuple(p for p in range(3,v+1,2) if v%p==0 and all(p%q for q in range(2,isqrt(p)+1)))
        rad=prod(ps); s=v//rad; phi=s*prod(p-1 for p in ps)
        R=abw(ps,b*s)
        assert R==F(C,2**(b*phi))
        counts['independent_moebius_comparisons']+=1

# Further subset controls not confined to the small consecutive v above.
for k in range(1,5):
    for ps in combinations([3,5,7,11,13,17],k):
        for d in [1,2,4,8]:
            abw(ps,d)
            counts['additional_radical_controls']+=1

# Count exact radical cores independently by enumerating all exponent vectors.
def check_cores(ms):
    r=len(ms); P=prod(ms); tau=prod(m+1 for m in ms)
    seen=set(); even_count=0; odd_count=0
    for ks in product(*(range(m+1) for m in ms)):
        if not any(ks): continue
        core=tuple(max(k-1,0) for k in ks)
        if sum(k>0 for k in ks)%2:
            seen.add(core); odd_count+=1
        else: even_count+=1
    C=P-(prod(m-1 for m in ms) if r%2==0 else 0)
    assert len(seen)==C and even_count+odd_count==tau-1
    assert C<=P
    D=tau-P
    if r>=2:
        assert D>=1+sum(ms) and D>=2**r-1
        assert 4*tau<=(D+1)**2
    if r==2: assert tau-C==ms[0]*ms[1]+2
    counts['core_count_controls']+=1
    counts['enumerated_divisor_vectors']+=tau-1

for r in range(1,5):
    for ms in product(range(1,4),repeat=r): check_cores(ms)
rng=random.Random(1052)
for _ in range(250): check_cores(tuple(rng.randint(1,3) for _ in range(rng.randint(1,6))))

# Rational mixed-base obstruction and actual quotient containment.
for c in range(1,12):
    x=F(1,2**c)
    assert (x-x**3)/(1+x**3)>x**3
    for q in [3,5,7,11,13]:
        Q=(2**(c*q)+1)//(2**c+1)
        for v in [3,5,7,9,11]:
            if v%q==0: continue
            d=c*v; QQ=(2**(d*q)+1)//(2**d+1)
            assert QQ%Q==0
            assert (1+x)/(1+x**q) > 1+F(1,2**d) > (1+F(1,2**d))/(1+F(1,2**(d*q)))
            counts['nested_mixed_base_controls']+=1

# Check known exact balances and actual packet allocations (all primes small enough for trial division).
def factors(z):
    out=Counter(); d=2
    while d*d<=z:
        while z%d==0: out[d]+=1; z//=d
        d+=1
    if z>1: out[z]+=1
    return out

def closure(roots):
    seen=set(); todo=list(roots)
    while todo:
        p=todo.pop(); assert p not in seen
        seen.add(p)
        for q,m in factors(p+1).items():
            if q not in (2,5): assert m==1; todo.append(q)
    return seen

known=[]
for a,e,P in [(2,1,{3}),(6,1,{3,7,13}),(18,4,{3,7,11,13,19,37,79,109,157,313})]:
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    b=a&-a; u=a//b
    cs={}; allS=set(); X=0; packets=[]
    for v in range(1,u+1,2):
        if u%v: continue
        C=(2**(b*v)+1)//prod(z for j,z in cs.items() if v%j==0)
        cs[v]=C
        fs=factors(C); S=closure(p for p in fs if p not in (2,5)); assert S.isdisjoint(allS)
        allS|=S; T=fs[5]+sum(factors(p+1)[5] for p in S); H=sum(factors(p+1)[2] for p in S)
        assert prod(F(p+1,p) for p in S)==F(2**H*5**T,C)
        X+=T; packets.append({'v':v,'C':C,'T':T,'ordinary_vertices':sorted(S)})
    S5=closure(p for p in factors(5**e+1) if p not in (2,5))
    assert allS.isdisjoint(S5) and allS|S5==P
    assert X<=e
    if u>1:
        ms=list(factors(u).values()); Codd=prod(ms)-(prod(m-1 for m in ms) if len(ms)%2==0 else 0)
        assert len(cs)-Codd<=X+(0 if e%2 else 1) # b=2 controls
    known.append({'a':a,'e':e,'X':X,'packets':packets}); counts['actual_balance_controls']+=1

# Base charge exclusion rational comparisons (not an audit of Graham's theorem).
for b in range(4,101):
    x=F(1,2**b)
    assert F(5,4)/(1+x)<F(4,3)
    assert F(5,2)/(1+x)>2
    if b>=8: assert 2/(1+x)*F(320,313)>2
    counts['base_charge_controls']+=1

print(json.dumps({'status':'CYCLOTOMIC_PARITY_EXACT_CONTROLS_PASSED','counts':dict(counts),'known':known,'lean_kernel_verified':False,'original_H2_proved':False},indent=2,sort_keys=True))
