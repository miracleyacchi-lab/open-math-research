#!/usr/bin/env python3
"""Exact controls for shared-denominator template expansion and digit inequalities.
Synthetic smooth-row forests, not purported prime forests/UPN witnesses.
"""
from collections import Counter
from itertools import product
from random import Random
from math import prod
from fractions import Fraction

def plus(a,b): return (a[0]+b[0],a[1]+b[1])
def scale(a,k): return (k*a[0],k*a[1])
def val(a): return (2**a[0])*(5**a[1])
def sumexp(xs):
    h=w=0
    for a,b in xs:h+=a;w+=b
    return h,w

# Node ('base',smooth exponent pair,children)
# or ('block',tuple of exponent pairs,repeat count,child).
def eval_tree(node):
    if node[0]=='base':
        _,u,ch=node
        return val(u)*prod(map(eval_tree,ch))-1
    _,t,k,ch=node
    M=prod(map(val,t));v=sum(prod(map(val,t[j+1:])) for j in range(len(t)))
    return M**k*eval_tree(ch)-v*((M**k-1)//(M-1))

def budget(node):
    if node[0]=='base':
        _,u,ch=node
        return plus(u,sumexp(map(budget,ch)))
    _,t,k,ch=node
    return plus(scale(sumexp(t),k),budget(ch))

def leaves(node):
    if node[0]=='base':
        ch=node[2]
        return sum(map(leaves,ch)) if ch else 1
    return leaves(node[3])

def widths(node):
    if node[0]=='base':
        ans=Counter()
        for ch in node[2]:ans.update(widths(ch))
        return ans
    _,t,k,ch=node
    ans=widths(ch)
    if k>=2:
        m=sumexp(t);ans[m]=max(1,ans[m])
    return ans

# terms (sign,smooth exponent pair, tuple of (M,k) formal binomial/denominator atoms)
def mult_terms(parts):
    out=[(1,(0,0),())]
    for part in parts:
        out=[(a*b,plus(x,y),f+g) for a,x,f in out for b,y,g in part]
    return out

def expand(node):
    if node[0]=='base':
        _,u,ch=node
        return [(sgn,plus(e,u),atoms) for sgn,e,atoms in mult_terms([expand(c) for c in ch])]+[(-1,(0,0),())]
    _,t,k,ch=node
    m=sumexp(t);mk=scale(m,k)
    leading=[(s,plus(e,mk),atoms) for s,e,atoms in expand(ch)]
    corr=[(-1,sumexp(t[j+1:]),((m,k),) if k>=2 else ()) for j in range(len(t))]
    return leading+corr

# Multiply by G, keeping all signed monomials (not combining terms).
def clear(term,cap):
    s,e,atoms=term
    remaining=cap-Counter(m for m,k in atoms)
    count=Counter(m for m,k in atoms)
    assert all(count[m]<=cap[m] for m in count)
    out=[(s,e)]
    # one factor M-1 for each unselected denominator copy
    for m,c in remaining.items():
        for _ in range(c):
            out=[z for a,x in out for z in ((a,plus(x,m)),(-a,x))]
    # selected binomial M^k-1, replacing one copy of M-1
    for m,k in atoms:
        out=[z for a,x in out for z in ((a,plus(x,scale(m,k))),(-a,x))]
    return out

def stretch_profile(node):
    T=0
    while node[0]=='block':
        T+=len(node[1]);node=node[3]
    out=[T]
    for ch in node[2]:out+=stretch_profile(ch)
    return out

def random_tree(rng,depth):
    children=[]
    if depth>0 and rng.random()<0.70:
        children=[random_tree(rng,depth-1) for _ in range(rng.choice((1,1,2)))]
    node=('base',rng.choice(((2,0),(1,1),(3,0),(1,2))),children)
    for _ in range(rng.randrange(3) if depth<2 else rng.randrange(2)):
        t=rng.choice((((1,0),),((3,0),),((1,1),),((1,0),(3,0),(1,0))))
        node=('block',t,rng.randint(1,3),node)
    return node

rng=Random(1052)
forest_controls=terms_controls=repeat_savings=0
for _ in range(700):
    forest=[random_tree(rng,rng.randrange(3)) for _ in range(rng.randint(1,2))]
    cap=Counter()
    for tr in forest:cap.update(widths(tr))
    S=sum(cap.values())
    if S>10:continue  # only bounds the size of this synthetic regression
    G=prod((val(m)-1)**s for m,s in cap.items())
    E=sumexp(scale(m,s) for m,s in cap.items())
    H,W=sumexp(map(budget,forest))
    assert 2*E[0]<=H and 2*E[1]<=W and G<=val(E)
    assert S<=leaves(('base',(1,0),forest))*len(cap)
    ts=[x for tr in forest for x in stretch_profile(tr)]
    pre=mult_terms([expand(tr) for tr in forest])
    assert len(pre)<=prod(2+t for t in ts)
    nterms=0;acc=0
    for atom in pre:
        cleared=clear(atom,cap)
        assert len(cleared)==2**S
        for s,(h,w) in cleared:
            assert h<=H+E[0] and w<=W+E[1]
            acc+=s*val((h,w))
        nterms+=len(cleared)
    assert acc==G*prod(map(eval_tree,forest))
    assert nterms<=2**S*prod(2+t for t in ts)
    # compare with naive product over all repeated blocks
    def countall(tr):
        if tr[0]=='base':return sum(countall(t) for t in tr[2])
        return int(tr[2]>=2)+countall(tr[3])
    repeat_savings+=int(S<sum(map(countall,forest)))
    forest_controls+=1;terms_controls+=nterms
print("synthetic forest controls",forest_controls,"signed monomials",terms_controls,
      "strict denominator reuse cases",repeat_savings)

def transitions(n):
    # includes zeros outside both ends; bit_count(n xor n<<1) counts changes
    return (n^(n<<1)).bit_count()
def interior(n,b):
    c=0
    while n:
        n,d=divmod(n,b);c+=int(0<d<b-1)
    return c
binary=five=0
for a in range(3,26,2):
    Q=(2**a+1)//3
    for G in range(1,2**((a-1)//2)+1):
        if G%3==0:continue
        assert 2*transitions(G*Q)>=a-5
        binary+=1
for e in range(2,13):
    Q=(5**e+1)//2
    # G^2<5^e; exact condition, odd G
    from math import isqrt
    for G in range(1,isqrt(5**e-1)+1,2):
        assert 2*interior(G*Q,5)>=e-3
        five+=1
print("binary digit lower controls",binary,"quinary digit lower controls",five)
# Direct signed additions: increase of transition/interior score.
digit_controls=0
for b in (2,5):
    for _ in range(5000):
        x=rng.randrange(10**8);y=b**rng.randrange(9)
        score=transitions if b==2 else lambda z:interior(z,b)
        inc=2 if b==2 else 1
        assert score(x+y)<=score(x)+inc
        if x>=y:assert score(x-y)<=score(x)+inc
        digit_controls+=1
print("signed power digit controls",digit_controls)
# Independent rational products for exact source-shaped digit test.
for a in range(3,31,2):
    for G in (1,7,11,25):
        if G*G<=2**(a-1):
            r=Fraction(G,3)*(2**a+1)
            assert r.denominator==1 and 2*transitions(r.numerator)>=a-5
print("all exact controls PASS")
