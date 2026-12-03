#!/usr/bin/env python3
"""Independent direct modular exponentiation and larger, norm-free candidate set."""
from collections import Counter
import json
C=10000;T=10**300
H=0;m=8
while m<=T:m*=5;H+=1

def value(q,h):
    mod=5**(h+1)
    chi=1 if q%8 in (1,7) else -1
    z=(pow(2,q,mod)+chi*pow(2,(q+1)//2,mod)+1)%mod
    assert z%5==0
    return z//5

def lift(c):
    x=c;m=8;rows=[x]
    for h in range(1,H+1):
        hit=[x+k*m for k in range(5) if value(x+k*m,h)==5**h-1]
        assert len(hit)==1
        x=hit[0];m*=5;rows.append(x)
    return rows

def exactw(q,h):
    while value(q,h+1)==5**(h+1)-1:h+=1
    return h

# Generate candidates at each exact valuation using the old elementary
# bound 36q<C*5^w alone, without the new norm inequality.
counts=Counter();hits=[];tail=[];residues={}
a=json.load(open('audit.json'))
for c in (1,3):
    xs=lift(c);residues[str(c)]=[xs[i] for i in (4,10,20,50,100,H)]
    assert residues[str(c)]==a['residue_checkpoints'][str(c)]
    assert xs[4]==(3649 if c==1 else 67)
    def inspect(q,w):
        assert C<q<=T and w>=4 and w%2==0
        counts['exact_even_valuation_candidates']+=1
        p=5**w
        # Independent solve: (6q)L = -1 modulo 5^w. Since J <= Cq/(6q+1),
        # a feasible L satisfies L <= (5^w floor(Cq/(6q+1))-1)/(6q).
        # L must be in one residue class modulo 5^w.
        r=(-pow(6*q,-1,p))%p
        Jcap=C*q//(6*q+1)
        Lcap=(p*Jcap-1)//(6*q)
        assert 0<r<p
        if r>Lcap:counts['reject_CRT_budget']+=1;return
        J=(6*q*r+1)//p
        assert (6*q*r+1)%p==0 and 1<=J<=Jcap
        hits.append([q,w,J,r])
    for w in range(4,H,2):
        p=5**w;m=8*p;x=xs[w]
        lim=min(T,(C*p-1)//36)
        for q in range(x+max(0,(C+1-x+m-1)//m)*m,lim+1,m):
            counts['residue_candidates']+=1
            if (q-xs[w+1])%(5*m)==0:counts['higher_valuation']+=1;continue
            inspect(q,w)
    q=xs[H]
    if C<q<=T:
        w=exactw(q,H);tail.append([q,w])
        if w%2==0:inspect(q,w)
        else:counts['tail_odd_valuation']+=1
assert tail==a['tail'] and not hits
# Cross-check the norm formula through trace recurrence rather than ring products.
# Norm(alpha^n+c) = 12^n + c S_n + c^2, S_n=alpha^n+alpha_bar^n.
controls=0
for chi in (-1,1):
    S=[2,-2*chi]
    for i in range(2,24*500+1):S.append(-2*chi*S[-1]-12*S[-2])
    for L in range(1,501):
        c=2**(12*L-2);N=12**(24*L)+c*S[24*L]+c*c
        assert 0<N<5**(38*L+1);controls+=1
print(json.dumps(dict(C=C,T=str(T),H=H,counts=counts,norm_size_controls=controls,tail=tail,residue_checkpoints=residues,survivors=hits),sort_keys=True,indent=2))
