#!/usr/bin/env python3
"""Exact necessary-condition sieve, no primality assumption on q candidates."""
import json
from math import gcd
from collections import Counter

C=10000
T=10**300
JMAX=(C-1)//6
H=1
while 8*5**H<=T:H+=1

def lifts(c):
    # maintain y=2^((x+1)/2) and step multiplier for one large modulus.
    M=5**(H+2);chi=1 if c==1 else -1
    x=c;y=pow(2,(x+1)//2,M);step=pow(2,4,M);p=1
    out=[x]
    for h in range(1,H+1):
        p*=5
        hit=[];z=y
        for k in range(5):
            if (z*z+2*chi*z+12)%(5*p)==0:hit.append((k,z))
            z=z*step%M
        assert len(hit)==1
        k,y=hit[0];x+=k*8*(p//5);step=pow(step,5,M)
        assert 0<x<8*p and x%8==c
        out.append(x)
    return out

def vcharge(q):
    chi=1 if q%8==1 else -1
    h=1
    while True:
        M=5**(h+1);y=pow(2,(q+1)//2,M)
        if (y*y+2*chi*y+12)%M:return h-1
        h+=1

# Ring Z[alpha], alpha^2=-2chi alpha-12, independent norm identity.
def mul(x,y,chi):
    a,b=x;c,d=y
    return (a*c-12*b*d,a*d+b*c-2*chi*b*d)

def pw(n,chi):
    a=(1,0);b=(0,1)
    while n:
        if n&1:a=mul(a,b,chi)
        n//=2;b=mul(b,b,chi)
    return a

# exact norm size controls, not a proof by extrapolation
assert 12**24<5**38 and 4<5
norm_checks=0
for chi in (-1,1):
    for L in range(1,501):
        a,b=pw(24*L,chi);a+=2**(12*L-2)
        N=a*a-2*chi*a*b+12*b*b
        assert 0<N<5**(38*L+1)
        norm_checks+=1

# A synthetic actual congruence fixture: for q at exact even valuation w,
# the least J realizes the congruence (not necessarily prime/forest valid).
# Verify the norm divisibility directly at manageable L.
fixtures=0
for c in (1,3):
    for q in range(c,20001,8):
        if q<=3 or q%5==0:continue
        w=vcharge(q)
        if w<2 or w%2:continue
        P=5**w;J=pow(P,-1,6*q);L=(P*J-1)//(6*q)
        if L<=0 or L>500:continue
        chi=1 if c==1 else -1
        a,b=pw(24*L,chi);a+=2**(12*L-2)
        N=a*a-2*chi*a*b+12*b*b
        assert N%(5**(w+1))==0 and w<38*L
        fixtures+=1

# By previous theorem, all composite s, or nonexceptional prime s, are
# impossible under M2<=C*s for s>C. For s<=C use M2>10^8.
# Only the two lifted branches remain for q>C; all integer q are retained
# until the exact J condition. No unproved primality claim is used.
counts=Counter();survivors=[];tail=[];residues={}
for c in (1,3):
    xs=lifts(c);assert xs[4]==(3649 if c==1 else 67)
    residues[c]=[xs[i] for i in (4,10,20,50,100,H)]
    def inspect(q,w):
        counts['exact_even_valuation_candidates']+=1
        assert q>C and q<=T and q%8==c and w>=4 and w%2==0
        P=5**w
        if 36*q>=C*P:counts['reject_first_size']+=1;return
        J=pow(P,-1,6*q)
        if J>C*q//(6*q+1):counts['reject_child_budget']+=1;return
        L=(P*J-1)//(6*q)
        assert L>=1 and (P*J-1)%(6*q)==0
        if w>=38*L:counts['reject_norm']+=1;return
        survivors.append([q,w,J,L])
    for w in range(4,H,2):
        P=5**w;M=8*P;x=xs[w]
        cap=min(T,(P*JMAX-1)//(6*(w//38+1)))
        if cap<x:continue
        k0=max(0,(C+1-x+M-1)//M);k1=(cap-x)//M
        for k in range(k0,k1+1):
            q=x+k*M;counts['residue_candidates']+=1
            if (q-xs[w+1])%(5*M)==0:counts['higher_valuation']+=1;continue
            inspect(q,w)
    q=xs[H]
    if C<q<=T:
        w=vcharge(q);assert w>=H
        tail.append([q,w])
        if w%2==0:inspect(q,w)
        else:counts['tail_odd_valuation']+=1
assert not survivors,survivors
# safe majorant of the cited Yu specialization; used only in the proof.
assert 96**6*8*3*2*5*48*2<10**18
print(json.dumps(dict(C=C,T=str(T),H=H,JMAX=JMAX,counts=counts,norm_size_controls=norm_checks,norm_divisibility_fixtures=fixtures,tail=tail,residue_checkpoints=residues,survivors=survivors),sort_keys=True,indent=2))
