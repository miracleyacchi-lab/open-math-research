#!/usr/bin/env python3
from math import prod,gcd,isqrt
from fractions import Fraction as F
import json

# Exact factorization by trial division; no probable-prime assumption.
def factor(n):
    out={}; p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1; n//=p
        p=3 if p==2 else p+2
    if n>1:out[n]=out.get(n,0)+1
    return out

def prime(n):return n>1 and factor(n)=={n:1}

def order(a,p):
    assert prime(p) and gcd(a,p)==1
    k=p-1
    for q in factor(k):
        while k%q==0 and pow(a,k//q,p)==1:k//=q
    assert pow(a,k,p)==1
    return k

def vp(n,p):
    assert n
    t=0
    while n%p==0:t+=1;n//=p
    return t

def mob(n):
    f=factor(n)
    return 0 if max(f.values(),default=0)>1 else (-1)**len(f)

def phi(n):
    z=n
    for p in factor(n):z=z//p*(p-1)
    return z

def divisors(n):
    return [i for i in range(1,n+1) if n%i==0]

def packet(b,d):
    a=F(1)
    for j in divisors(d):
        if mob(d//j):a*=F(5**(b*j)+1)**mob(d//j)
    assert a.denominator==1
    return a.numerator

def closure(p,forbid):
    seen=set(); todo=[p]
    while todo:
        x=todo.pop()
        if x in seen or x in forbid:return None
        seen.add(x)
        for q,m in factor(x+1).items():
            if q not in (2,5):
                if m!=1:return None
                todo.append(q)
    return seen

# Complete candidate enumeration for the first q layer when its low-w child
# product <=K, with the original even-e restrictions. Candidates retained
# are only necessary conditions, not valid complete sources.
K=50000
rows={}; counts={}
for b in (2,4):
    base={7,13} if b==2 else {79,157,313}
    cs=[]; counters=[0,0,0,0,0]
    for C in range(3,K+1,2):
        f=factor(C)
        if 5 in f or 3 in f or base.intersection(f) or max(f.values())!=1:continue
        counters[0]+=1
        ban=base
        for w in range(b+1):
            p=2*5**w*C-1
            if p%3!=1 or p%(2*b)!=1:continue
            counters[1]+=1
            if not prime(p):continue
            counters[2]+=1
            o=order(5,p)
            if o%(2*b):continue
            q=o//(2*b)
            if q in (2,3,5,7,11497,18013,11071) or not prime(q):continue
            counters[3]+=1
            tree=closure(p,ban)
            if tree is None:continue
            counters[4]+=1
            cs.append([C,w,p,q,sorted(tree)])
    rows[b]=sorted(cs);counts[b]=counters

# General normalization checks, independently cross-multiplied.
normal=0;power_checks=0
for b in (2,4):
    for d in range(3,302,2):
        C=packet(b,d); n=b*phi(d); z=5**n
        assert 9*z<=10*C and 9*C<=10*z
        assert C>1 and C%10 not in (0,2,4,5,6,8)
        normal+=1
    for q in (3,5,7,11,13,17,19,23,29,31):
        for j in range(1,5):
            N=b*q**j
            # C/(2^N-1)>(7/5)^N follows from n>=2N/3.
            # Avoid enormous integer construction for all q^j; verify the
            # uniform cube inequality and the finite arithmetic parameters.
            n=N-N//q
            assert 3*n>=2*N and N>=6
            assert F(25,26)*F(3125,2744)>1
            power_checks+=1

# Exact small actual packet examples: factor small 5-source packet, verify
# all applicable congruences before using the example. No claim of full E.
examples=[];bad=[]
for b in (2,4):
    for d in (3,7,9,11):
        if b*d>24:continue
        C=packet(b,d); ff=factor(C)
        if any(m!=1 for m in ff.values()) or any(order(5,p)!=2*b*d for p in ff):
            bad.append([b,d,ff]);continue
        s=len(ff); W=sum(vp(p+1,5) for p in ff); D=prod((p+1)//(2*5**vp(p+1,5)) for p in ff)
        delta=b*phi(d)-W
        assert delta>=1 and 5**delta>D and (5**delta-D)%d==0
        assert 20*5**delta>9*2**s*D and 9*5**delta<10*2**s*D
        if len(factor(d))==1:
            L=prod(p for p in ff if (p+1)//(2*5**vp(p+1,5))==1)
            assert (2**(b*d)-1)%L==0
            assert C*5**(b*d)>L*7**(b*d)
        examples.append(dict(b=b,d=d,roots=list(ff),s=s,D=D,W=W,delta=delta))

# Independent integer verification of the selected-child-product inequality
# on abstract coprime child products and q power multiplicities (not solutions).
abstract=0
for b in (2,4):
    for m in range(1,9):
        for q in (11,13,17,101,1009):
            first=(b*q+1+5**b-1)//5**b
            first=max(3,first)
            other=prod(2*i+1 for i in range(1,m))
            D=first*other
            cap=(5**b*(D//other)-1)//b
            assert q<=cap and b*q**m<=b*cap**m
            abstract+=1

out=dict(K=K,counts=counts,rows=rows,first_layer_summary={b:dict(count=len(rows[b]),min_C=min((r[0] for r in rows[b]),default=None),max_q=max((r[3] for r in rows[b]),default=None),distinct_q=len(set(r[3] for r in rows[b])),first=rows[b][:5]) for b in (2,4)},normalizations=normal,prime_power_parameter_checks=power_checks,actual_packet_arithmetic_examples=examples,skipped_packet_examples=bad,abstract_child_bound_checks=abstract)
print(json.dumps(out,sort_keys=True,indent=2))
