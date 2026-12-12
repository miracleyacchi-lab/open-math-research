"""All-size residual leaf-count envelope for the single-five exact balance.
Usage: python check.py [--independent]. Finite arithmetic only; proof is separate.
"""
from fractions import Fraction as F
from math import isqrt, prod
from collections import defaultdict
import json, sys
B=2**20
FORBIDDEN={3,5,79,157,313}
BASE=F(4,3)*F(320,313)*F(2**21+2,2**21+1)*(1+F(1,2**40))**2
U=lambda q:F(q+1,q-1)

def primary():
    spf=list(range(B+2))
    for p in range(2,isqrt(B+1)+1):
        if spf[p]==p:
            for j in range(p*p,B+2,p):
                if spf[j]==j:spf[j]=p
    masks={}; leaves=[]; parents=defaultdict(list)
    for p in range(7,B+1,6):
        if p in FORBIDDEN or spf[p]!=p:continue
        n=p+1;ch=[];valid=True
        while n>1:
            q=spf[n];w=0
            while n%q==0:n//=q;w+=1
            if q not in (2,5):
                if w!=1 or q not in masks:valid=False;break
                ch.append(q)
        if not valid:continue
        mask=0
        for q in ch:
            if mask&masks[q]:break
            mask|=masks[q]
        else:
            if not ch:mask=1<<len(leaves);leaves.append(p)
            else:parents[min(ch)].append(p)
            masks[p]=mask
    caps={}
    for p in reversed(masks):
        m=2+6*max(0,((B+1)//p-2)//6+1)
        assert m*p-1>B and (m==2 or (m-6)*p-1<=B)
        caps[p]=F(p+1,p)*max([U(m*p-1)]+[caps[q] for q in parents[p]])
    return len(masks),{p:caps[p] for p in leaves}

def independent():
    # Eratosthenes primality, trial division and literal full descendant sets.
    sieve=bytearray(b'\x01')*(B+2);sieve[:2]=b'\x00\x00'
    for p in range(2,isqrt(B+1)+1):
        if sieve[p]:sieve[p*p::p]=b'\x00'*((B+1-p*p)//p+1)
    primes=[p for p in range(2,isqrt(B+1)+1) if sieve[p]]
    trees={};leaves=[];links=defaultdict(list)
    for p in range(7,B+1,6):
        if p in FORBIDDEN or not sieve[p]:continue
        n=p+1;ch=[];valid=True
        for q in primes:
            if q*q>n:break
            if n%q:continue
            w=0
            while n%q==0:n//=q;w+=1
            if q not in (2,5):
                if w!=1 or q not in trees:valid=False;break
                ch.append(q)
        if not valid:continue
        if n>1 and n not in (2,5):
            if n not in trees:continue
            ch.append(n)
        seen={p}
        for q in ch:
            if seen.intersection(trees[q]):break
            seen.update(trees[q])
        else:
            trees[p]=frozenset(seen)
            if not ch:leaves.append(p)
            else:links[min(ch)].append(p)
    # Independent recursion: path product up to first label beyond B, using all admissible links.
    from functools import lru_cache
    @lru_cache(None)
    def cap(p):
        q=2*p-1
        while q<=B:q+=6*p
        return F(p+1,p)*max([U(q)]+[cap(t) for t in links[p]])
    return len(trees),{p:cap(p) for p in leaves}

def high_tail():
    # sum 4/(2^h*5^w) over the entire smooth grid 2^h*5^w>B+1.
    w=0;s=F(0)
    while 5**w<=B+1:
        h=1
        while 2**h*5**w<=B+1:h+=1
        s+=F(8,2**h*5**w);w+=1
    return s+F(5,5**w)

def upward(x,d=12):
    v=(x.numerator*10**d+x.denominator-1)//x.denominator
    return f'{v//10**d}.{v%10**d:0{d}d}'

def main():
    n,caps=independent() if '--independent' in sys.argv else primary()
    ranked=sorted(caps,key=lambda p:(caps[p],-p),reverse=True)
    assert n==1392 and len(ranked)==23
    high=U(B+1);s=high_tail();assert 0<s<1
    assert all(c>high for c in caps.values())
    # At most eight small residual leaves, ALL possible larger leaves.
    top8=BASE*prod(caps[p] for p in ranked[:8]);bound=top8/(1-s)
    assert bound<F(2)
    # For exactly 9 residual leaves (11 total): each of the best eight must occur.
    top9=BASE*prod(caps[p] for p in ranked[:9]);assert top9>=2
    forced=ranked[:8]
    omissions={}
    for p in forced:
        c=BASE*prod(caps[q] for q in [x for x in ranked if x!=p][:9]);assert c<2
        omissions[p]=upward(c)
    ninth=[p for p in ranked[8:] if top8*caps[p]>=2]
    assert sorted(ninth)==[1999,4999,5119,8191]
    assert top8*high<2
    # All-size omission tests, high-leaf tail included. No bound on L.
    allcap=BASE*prod(caps.values())/(1-s)
    mandatory=sorted(p for p in caps if allcap/caps[p]<2)
    assert {7,19,31,127,199,499}.issubset(mandatory)
    # Finite caps are exact fractions; reported decimals rounded UP only.
    print(json.dumps(dict(cutoff=B,eligible_trees=n,small_leaves=len(ranked),ranked=ranked,
        tail=[s.numerator,s.denominator],tail_upper=upward(s),
        top8_upper=upward(top8),all_large_leaves_top8_upper=upward(bound),
        top9_upper=upward(top9),mandatory_at_L11=sorted(forced),ninth_choices=sorted(ninth),
        omissions_L11=omissions,all_size_mandatory_leaves=mandatory,
        all_size_envelope_upper=upward(allcap),
        leaf_caps={p:[caps[p].numerator,caps[p].denominator] for p in ranked}),sort_keys=True))
if __name__=='__main__':main()
