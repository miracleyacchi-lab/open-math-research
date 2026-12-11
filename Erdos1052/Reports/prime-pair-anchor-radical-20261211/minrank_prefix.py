#!/usr/bin/env python3
"""Exact conditional prefix certificate at the 1951 branch's minimum rank.
Uses inherited mandatory core, source-free cutoff and rank lemma as inputs.
No primality acceptance above cutoff; high leaves are overestimated.
"""
from array import array
from collections import Counter,defaultdict
from functools import lru_cache
from fractions import Fraction as F
from math import isqrt,prod
import argparse,hashlib

BASE={7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,1951}
EXTRA={823,1459,2503,2539,997,1993,1249,1279,1999,4999,5119,8191,2917,2557,5077,5113}
B=1_000_000
T=F(3,2)/(1+F(1,2**38))/(1+F(1,5**41))
U=F(300000001,300000000)**2

def run(independent):
    # SPF primary; independent Eratosthenes plus exact trial factorization.
    if independent:
        sieve=bytearray(b'\x01')*(B+2);sieve[:2]=b'\x00\x00'
        for p in range(2,isqrt(B+1)+1):
            if sieve[p]:sieve[p*p::p]=b'\x00'*(((B+1-p*p)//p)+1)
        prime=lambda p: bool(sieve[p])
        ps=[p for p in range(2,10001) if prime(p)]
        def fac(n):
            out=[]
            for p in ps:
                if p*p>n:break
                if n%p==0:
                    k=0
                    while n%p==0:n//=p;k+=1
                    out.append((p,k))
            if n>1:out.append((n,1))
            return out
    else:
        sp=array('I',range(B+2))
        for p in range(2,isqrt(B+1)+1):
            if sp[p]==p:
                for j in range(p*p,B+2,p):
                    if sp[j]==j:sp[j]=p
        prime=lambda p:p>=2 and sp[p]==p
        ps=[p for p in range(2,10001) if prime(p)]
        def fac(n):
            out=[]
            while n>1:
                p=sp[n];k=0
                while n%p==0:n//=p;k+=1
                out.append((p,k))
            return out
    core=BASE|EXTRA;locks={}
    for p in core:
        for q,k in fac(p+1):
            if q not in (2,5):
                assert k==1 and locks.get(q,p)==p
                locks[q]=p
    G={};M={};I={};V={};leaves=[]
    for p in range(7,B+1,6):
        if p==487 or not prime(p):continue
        t={p};m=0;i=0;v=F(p+1,p);children=0
        for q,k in fac(p+1):
            if q in (2,5):continue
            if k!=1 or q not in G or locks.get(q,p)!=p or t&G[q]:break
            t.update(G[q]);m|=M[q];i+=I[q];v*=V[q];children+=1
        else:
            if children:i+=1
            else:m=1<<len(leaves);leaves.append(p)
            G[p]=frozenset(t);M[p]=m;I[p]=i;V[p]=v
    assert core<=G.keys()
    mand=0;need=[]
    for p in core:mand|=M[p];need.append((M[p],p))
    rows=[p for p in G if all(not(M[p]&m) or q in G[p] for m,q in need)]
    by=defaultdict(list)
    for p in rows:
        x=M[p]
        while x:
            b=x&-x;x^=b;by[b].append(p)
    high=[];H,W=40,25
    for h in range(1,H+1):
        for w in range(W+1):
            if (h+w)%2!=1:continue
            p=2**h*5**w-1
            if p<=B or any(p!=q and p%q==0 for q in ps):continue
            high.append(p)
    eta=2*(F(5,4*2**H)+F(1,4*5**W))
    cap=U*prod(F(p+1,p) for p in high)/(1-eta)
    def bit(rem):return 1<<(rem.bit_length()-1) if independent else rem&-rem
    @lru_cache(None)
    def best(rem,k):
        if k<0:return F(0)
        if not rem:return F(int(k==0))
        b=bit(rem);out=F(0) if b&mand else best(rem^b,k)
        for p in by[b]:
            if M[p]&rem==M[p] and I[p]<=k:
                out=max(out,V[p]*best(rem^M[p],k-I[p]))
        return out
    out=[];counts=Counter()
    def visit(rem,k,f,roots):
        counts['nodes']+=1
        if f>=F(3,2):counts['overshoot']+=1;return
        if f*best(rem,k)*cap<T:counts['gap']+=1;return
        if not rem:
            assert k==0
            out.append(tuple(sorted(roots)));return
        b=bit(rem)
        if not b&mand:visit(rem^b,k,f,roots)
        for p in by[b]:
            if M[p]&rem==M[p] and I[p]<=k:visit(rem^M[p],k-I[p],f*V[p],roots+(p,))
    visit((1<<len(leaves))-1,28,F(1),())
    out.sort();assert len(out)==len(set(out))
    sets=[set().union(*(G[p] for p in roots)) for roots in out]
    inter=set.intersection(*sets) if sets else set()
    all_internal=set.intersection(*[{p for p in S if I[p]>0} for S in sets]) if sets else set()
    print('branch=1951 cutoff=1000000 exact_low_nonleaf=28 eligible',len(G),'leaves',len(leaves),'rows',len(rows),'mandatory_leaves',mand.bit_count())
    print('screened_high_leaves',len(high),'root_factor_bound',str(U))
    print('counts',dict(sorted(counts.items())),'cache',best.cache_info())
    print('survivors',len(out),'digest',hashlib.sha256(repr(out).encode()).hexdigest())
    print('new_common_labels',sorted(inter-core))
    print('common_internal_labels',sorted(all_internal))
    print('common_all_labels',sorted(inter))
    return out,inter

if __name__=='__main__':
    a,x=run(False);b,y=run(True);assert (a,x)==(b,y)
    print('PASS: two exact algorithms agree; surviving necessary configurations are not solutions.')
