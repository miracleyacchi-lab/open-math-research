"""Exact arithmetic and independent source-closure controls, not a proof of H2.
The all-size pure-forest gap is an inherited theorem, replayed separately.
"""
from fractions import Fraction as F
from math import prod, factorial, isqrt
from collections import Counter
import json

L=F(2)-F(1,2**35)
T=F(1,2**38)
S=F(1,2**42)
Tplus=F(13,50*2**36)

def z(t): return F(5,6)*t+2*(1+t)*t/(1-t)
def margin(x,t,s): return 2*(1-z(t))*(1-s)-(1+x)*L
assert sum((F(25,36)**i/factorial(i) for i in range(5)), F(0))>2
assert margin(T,T,S)>0
assert margin(Tplus,Tplus,Tplus*Tplus)>0
assert margin(T,T,T*T)>0
assert (1+F(1,2**36))*L<2

# Exact trial division with no probable-prime acceptance.
def factors(n):
    C=Counter();d=2
    while d*d<=n:
        while n%d==0:
            C[d]+=1;n//=d
        d=3 if d==2 else d+2
    if n>1:C[n]+=1
    return C

def closure(a):
    src=2**a+1;pending=[src]; seen=set(); H=0
    while pending:
        v=pending.pop(); f=factors(v);H+=f.pop(2,0)
        for q,m in f.items():
            if m!=1 or q in seen:return None
            seen.add(q);pending.append(q+1)
    return seen,H

def independent_closure(a):
    # Queue-free descending multiset elimination using direct prime divisors.
    f=factors(2**a+1); supply=Counter(f); labels=set(); h=0
    if any(m!=1 for m in f.values()):return None
    while supply:
        p=max(supply);m=supply.pop(p)
        if m!=1 or p in labels:return None
        labels.add(p);g=factors(p+1);h+=g.pop(2,0)
        for q,k in g.items():
            if q>=p:return None
            supply[q]+=k
    return labels,h

found=[]; rows=[]
for a in range(1,36):
    c=closure(a);c2=independent_closure(a)
    assert c==c2
    if c is None:rows.append([a,'supply conflict']);continue
    P,H=c;n=2**a*prod(P)
    ratio=F(2**a+1,2**a)*prod((F(p+1,p) for p in P),start=F(1))
    assert ratio==F(2**H,2**a)
    if H==a+1:found.append(n)
    rows.append([a,H,sorted(P)])
assert found==[6,60,87360]

# Independently evaluate exact directed source reachability on known examples.
fixtures=[{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},{2:6,3:1,5:1,7:1,13:1}, {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]
reach=[]
for d in fixtures:
    n=prod(p**f for p,f in d.items())
    assert prod(p**f+1 for p,f in d.items())==2*n
    G={p:set(factors(p**f+1)) for p,f in d.items()}
    for p in G:assert G[p]<=set(d)
    for p in G:
        seen={p}
        while True:
            nx=seen|set().union(*(G[q] for q in seen))
            if nx==seen:break
            seen=nx
        assert seen==set(d)
    R={p for p,f in d.items() if p!=2 and f>1}
    if R: assert min(R)<=max(G[2])
    reach.append({'n':n,'bases':len(d),'ordered_reachable_pairs':len(d)**2,'R':sorted(R)})

# Exact elementary majorants. Synthetic integer rows, not UP witnesses.
counts={'ordinary_start':0,'mixed_leaf':0,'charge_products':0}
qs=[3,5,7,11,19,97,1009]
for q in qs:
    for r in range(3,201,2):
        for h in range(1,9):
            p=2**h*q*r-1
            assert F(2,p-1)<=F(1,(q-1)*r)
            counts['ordinary_start']+=1
    for w in range(1,8):
        for h in range(1,12):
            M=q**w;p=2**h*M-1
            assert F(2,p-1)<=F(2,2**h)*F(1,M-1)<=F(2,2**h)*(1+F(1,q-1))/M
            counts['mixed_leaf']+=1
for mask in range(1<<len(qs)):
    t=sum((F(1,q-1) for i,q in enumerate(qs) if mask>>i&1),F(0))
    if t>=1:continue
    val=prod((F(q,q-1) for i,q in enumerate(qs) if mask>>i&1),start=F(1))
    assert val-1<=t/(1-t)
    counts['charge_products']+=1
print(json.dumps(dict(status='PASS',target=str(L),T=str(T),Tplus=str(Tplus),two_parameter_margin=str(margin(T,T,S)),one_parameter_margin=str(margin(Tplus,Tplus,Tplus*Tplus)),squarefree_checked=35,squarefree_n=found,squarefree_rows=rows,reachability=reach,arithmetic=counts),indent=2))
