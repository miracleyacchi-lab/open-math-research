#!/usr/bin/env python3
"""Exact, all-size tail plus independent bounded-prefix forest certificates."""
from fractions import Fraction as Q
from math import isqrt, prod
from functools import lru_cache
from collections import defaultdict
import json

B=2**18
K=6

def primary():
    # Smallest-prime-factor sieve and ascending full descendant closure.
    sp=list(range(B+2))
    for p in range(2,isqrt(B+1)+1):
        if sp[p]==p:
            for n in range(p*p,B+2,p):
                if sp[n]==n:sp[n]=p
    trees={};leaves=[];opts={};minimal=[]
    for p in range(7,B+1,2):
        if sp[p]!=p or p%3!=1:continue
        x=p+1;fs={}
        while x>1:
            q=sp[x];fs[q]=fs.get(q,0)+1;x//=q
        fs.pop(2);w=fs.pop(5,0)
        if any(e!=1 or q not in trees for q,e in fs.items()):continue
        mask=0;charged=bool(w);f=Q(p+1,p)
        for q in fs:
            m,c,z=trees[q]
            if mask&m:break
            mask|=m;charged|=c;f*=z
        else:
            if not fs:mask=1<<len(leaves);leaves.append(p)
            trees[p]=(mask,charged,f)
            if w and not any(trees[q][1] for q in fs):minimal.append(p)
            key=(mask,int(charged));v=f*Q(B+2,B)
            opts[key]=max(opts.get(key,Q(0)),v)
    by=[[] for _ in leaves]
    for (m,k),v in opts.items():
        for i in range(len(leaves)):
            if m>>i&1:by[i].append((m,k,v))
    @lru_cache(None)
    def dp(mask,k):
        if not mask:return Q(1)
        i=(mask&-mask).bit_length()-1
        best=dp(mask^(1<<i),k)
        for m,c,v in by[i]:
            if c<=k and m&mask==m:best=max(best,v*dp(mask^m,k-c))
        return best
    result=[Q(4,3)*dp((1<<len(leaves))-1,k) for k in range(K+1)]
    return result, len(trees), leaves, len(opts), dp.cache_info().currsize, minimal[:7]

def independent():
    # Independent prime enumeration, trial division, full label sets,
    # exact products recomputed directly, largest-leaf packing recursion.
    small=[]
    for x in range(2,isqrt(B+1)+1):
        if all(x%q for q in small if q*q<=x):small.append(x)
    def isprime(n):return n>=2 and all(n%q for q in small if q*q<=n)
    def factor(n):
        out=[]
        for q in small:
            if q*q>n:break
            while n%q==0:out.append(q);n//=q
        if n>1:out.append(n)
        return out
    d={};L=[];opt={};minimal=[]
    for p in range(7,B+1,6):
        if not isprime(p):continue
        fs=factor(p+1);child=[x for x in fs if x not in (2,5)]
        if len(set(child))!=len(child) or any(q not in d for q in child):continue
        labels={p};leaves=set()
        for q in child:
            A,C=d[q]
            if labels&A:break
            labels.update(A);leaves.update(C)
        else:
            if not child:leaves.add(p);L.append(p)
            d[p]=(frozenset(labels),frozenset(leaves))
            cost=int(any((v+1)%5==0 for v in labels))
            if (p+1)%5==0 and all((v+1)%5 for v in labels if v!=p):minimal.append(p)
            F=prod(Q(v+1,v) for v in labels)*Q(B+2,B)
            key=(frozenset(leaves),cost)
            opt[key]=max(opt.get(key,Q(0)),F)
    options=defaultdict(list)
    for (A,c),v in opt.items():
        for q in A:options[q].append((A,c,v))
    @lru_cache(None)
    def best(A,k):
        if not A:return Q(1)
        q=max(A);ans=best(A-{q},k)
        for C,c,v in options[q]:
            if c<=k and C<=A:ans=max(ans,v*best(A-C,k-c))
        return ans
    result=[Q(4,3)*best(frozenset(L),k) for k in range(K+1)]
    return result,len(d),L,len(opt),best.cache_info().currsize,minimal[:7]

def tail_w():
    # z=sum 2/(2^h 5^w), h>=1,w>=0,h+w odd, 2^h 5^w>B+1.
    z=Q(0);w=0
    while 2*5**w<=B+1:
        h=1 if w%2==0 else 2
        while 2**h*5**w<=B+1:h+=2
        z+=Q(8,3*2**h*5**w);w+=1
    for v in (w,w+1):
        h=1 if v%2==0 else 2
        z+=Q(8,3*2**h*5**v)*Q(25,24)
    return z

def tail_h():
    # Sum in the opposite order, with both infinite geometric tails.
    z=Q(0);h=1
    while 2**h<=B+1:
        w=0 if h%2 else 1
        while 2**h*5**w<=B+1:w+=2
        z+=Q(2,2**h*5**w)*Q(25,24);h+=1
    for u in (h,h+1):
        w=0 if u%2 else 1
        z+=Q(2,2**u*5**w)*Q(25,24)*Q(4,3)
    return z

def upper_decimal(q,d=12):
    a=(q.numerator*10**d+q.denominator-1)//q.denominator
    return str(a//10**d)+'.'+str(a%10**d).zfill(d)

def main():
    A=primary();C=independent();assert A[:4]==C[:4] and A[5]==C[5]
    z=tail_w();assert z==tail_h();assert z<1
    t=Q(1,2**16);zr=t+Q(15,4)*t/(1-t)
    q=65537;V=Q(q+1,q-1)
    # Full odd abundance, including 5^e, other repeats, removed ancestors.
    target=Q(2**19,2**18+1)
    caps=[v/(1-z) for v in A[0]]
    general=caps[-1]*V*(1+Q(1,5**41))/((1-zr)*(1-t*t))
    assert general<target
    # Direct prefix cap for q absent or q>B; no removed row <=B.
    single=caps[-1]*Q(B+2,B)*(1+Q(1,5**41))
    assert single<target
    thresholds=[]
    for cap in caps:
        R=target/(cap*(1+Q(1,5**41)))
        assert R>1
        cutoff=(R+1)/(R-1);q0=cutoff.numerator//cutoff.denominator+1
        assert cap*Q(q0+1,q0-1)*(1+Q(1,5**41))<target
        if q0>2:assert cap*Q(q0,q0-2)*(1+Q(1,5**41))>=target
        thresholds.append(q0)
    products=[prod(A[5][:i]) for i in range(1,8)]
    assert A[5]==[19,79,139,199,349,499,619]
    assert products[3]==41519161 and products[6]==4475743509125509
    print(json.dumps({'B':B,'K':K,'trees':A[1],'q_thresholds':thresholds,'minimal_smallest':A[5],'merge_products':products,'leaves':A[2],
      'packed_options':A[3],'memo_states':[A[4],C[4]],'tail':str(z),
      'prefix_upper':[upper_decimal(x) for x in A[0]],
      'all_size_caps':[upper_decimal(x) for x in caps],
      'general_odd_upper':upper_decimal(general),
      'single_odd_upper':upper_decimal(single),
      'target_lower':str(target),'margin':upper_decimal(target-general),
      'max_prefix_exact':str(A[0][-1]),'PASS':True},sort_keys=True))
if __name__=='__main__':main()
