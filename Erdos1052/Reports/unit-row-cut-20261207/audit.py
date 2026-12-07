"""Exact finite regression for unit-row cut proof. Not a proof of H2."""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from math import isqrt, prod
import json

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def factors(n):
    ans={}
    d=2
    while d*d<=n:
        while n%d==0: ans[d]=ans.get(d,0)+1;n//=d
        d+=1
    if n>1: ans[n]=ans.get(n,0)+1
    return ans

def row(p):
    f=factors(p+1);h=f.pop(2,0);w=f.pop(5,0)
    return h,w,f

def abundance(s):
    return prod((F(p+1,p) for p in s),start=F(1))

# Unary chains: exact modular return and lengths; no primality assumption
# on endpoint after its first composite.
returns=0; prime_edges=0; max_length=0
for s in range(3,2000,2):
    if not prime(s): continue
    assert (1+pow(2,s-1,s)*(s-1))%s==0
    returns+=1
    p=s; k=0
    while prime(2*p-1) and 2*p-1!=5:
        p=2*p-1;k+=1
        assert k<s-1 and p<=s*2**s
        prime_edges+=1
    max_length=max(max_length,k)

# Exhaustive state-space relaxation for tiny B: all ordinary primes<=B
# initially available (even if their true low rows are incompatible).
# An operation consumes a nonempty set, creates a prime p=2*prod-1>B.
# Every true cut can be embedded in this larger state space by leaving
# unused low vertices idle. Keep track of already generated labels.
closure_results={}
for B in [3,7,11,13]:
    initial=tuple(p for p in range(3,B+1,2) if p!=5 and prime(p))
    @lru_cache(None)
    def walk(frontier,used):
        best=max(frontier,default=B); count=1
        for k in range(1,len(frontier)+1):
            for ch in combinations(frontier,k):
                p=2*prod(ch)-1
                if p<=B or p in used or p in (2,5) or not prime(p): continue
                new=tuple(sorted(set(frontier)-set(ch)|{p}))
                val,c=walk(new,tuple(sorted((*used,p))))
                best=max(best,val);count+=c
        return best,count
    maximum,history_nodes=walk(initial,initial)
    closure_results[B]={'max_label':maximum,'states':walk.cache_info().currsize,'history_nodes':history_nodes}

# Gap proof: arbitrary finite ordinary subsets with F(I)<2, all tested e.
# Covers empty set, both sides of gap, and both denominator cases.
small=[3,7,11,13,19,31,37,43,47,53,59,61]
gap_checks=large=smallcase=0
for mask in range(1<<len(small)):
    s=[p for i,p in enumerate(small) if mask>>i&1];val=abundance(s)
    if val>=2: continue
    D=prod(s)
    for e in [1,2,3,4,5,6,8,10,20,41,60]:
        target=F(2*5**e,5**e+1)
        assert target!=val and abs(target-val)>=F(1,5*D*D)
        gap_checks+=1
        if 5**e>=4*D: large+=1;assert target-val>F(1,2*D)
        else: smallcase+=1

# Independent of actual source existence: test the private rational gap
# on profiles obeying exactly the scalar hypotheses. No H2 witnesses.
private_checks=private_large=private_small=0
for beta,gamma in [(2,5),(5,2)]:
    for C in range(1,13):
        K=C;J=3*K+1
        for z in range(-J,3):
            r=F(beta)**z*gamma**C
            if not F(2,3)<r<2:continue
            assert beta**J%r.denominator==0 and r!=1
            for mask in range(1<<5):
                ss=[p for i,p in enumerate([3,7,11,13,19]) if mask>>i&1]
                V=abundance(ss);D=prod(ss)
                # use D, not the enormous U(B), for the finite tests
                G=J+D.bit_length()+3
                for g in [1,2,3,5,10,G-1,G,G+1]:
                    R=r*(1+F(1,beta**g))
                    if R<=1:continue
                    assert abs(R-V)>=F(1,D*beta**(J+G))
                    private_checks+=1
                    if g>=G:private_large+=1
                    else:private_small+=1

# Numerical inequalities in exact integers (moderate sample; symbolic
# induction in proof handles all U, not these finite tests).
threshold_checks=0
for U in range(3,101):
    m=64*(U*U+1)
    assert 5*U**(2*U)*(16*(m+4)**2+2)<2**m
    threshold_checks+=1

# Complete local trees, including branches. Reject any ordinary factor
# repetition anywhere in each component. This tests the local model,
# not that a given root comes from either source.
def closure(p,seen):
    if p in seen or p in (2,5) or not prime(p): return False
    seen.add(p)
    h,w,ch=row(p)
    if any(v!=1 for v in ch.values()): return False
    return all(closure(q,seen) for q in ch)
local_trees=tail_checks=local_merges=0
for p in range(3,20000,2):
    if p==5 or not prime(p):continue
    seen=set()
    if not closure(p,seen):continue
    local_trees+=1
    assert sum(row(q)[1]==0 and row(q)[0]%2==0 for q in seen)<=3
    local_merges+=sum(len(row(q)[2])>=2 for q in seen)
    for m in range(1,15):
        assert sum((F(1,q) for q in seen if q>2**m),F(0))<=F(6*m*m+40*m+80,2**m)
        tail_checks+=1

# Known exact balances of the relevant two-base shape, outside H2.
controls=[(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])]
for a,e,s in controls:
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in s)==2**(a+1)*5**e*prod(s)
    assert sum(row(p)[1]==0 and row(p)[0]%2==0 for p in s)<=3
    assert abundance(s)==F(2*2**a*5**e,(2**a+1)*(5**e+1))

print(json.dumps({'modular_returns':returns,'prime_unary_edges':prime_edges,'max_unary_length':max_length,'unit_closure_relaxations':closure_results,'gap_checks':gap_checks,'large_gap_cases':large,'small_gap_cases':smallcase,'threshold_checks':threshold_checks,'local_trees':local_trees,'local_branch_rows':local_merges,'tail_checks':tail_checks,'known_E_controls':len(controls),'H2_examples':0,'private_checks':private_checks,'private_large_g':private_large,'private_small_g':private_small},sort_keys=True,indent=2))
