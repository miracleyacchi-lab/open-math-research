"""Finite exact arithmetic regressions, not an H2 proof or actual UPN controls."""
from math import gcd, prod
from fractions import Fraction
from sympy import Poly, cyclotomic_poly, symbols, factorint, n_order
import random
from pathlib import Path
R=random.Random(1052)
v=symbols("v")

# Integer-root coefficient lemma, including zeros of low coefficients.
n=0
for _ in range(2000):
    b=R.choice([2,5]); g=R.randrange(1,80); root=b**g
    a=[R.randrange(-100,101) for _ in range(R.randrange(1,12))]
    if not any(a): a[0]=1
    shift=R.randrange(0,8)
    cs=[0]*shift + [-root*a[0]]+[a[i-1]-root*a[i] for i in range(1,len(a))]+[a[-1]]
    first=next(c for c in cs if c)
    assert first%root==0 and abs(first)>=root and sum(abs(c) for c in cs)>=root
    assert sum(c*root**i for i,c in enumerate(cs))==0
    n+=1
print("integer-root coefficient:",n)

# Exact polynomial factorization and irreducibility, arbitrary odd a and t.
n_irred=n_fact=n_prim=0
for a in range(1,50,2):
    for t in range(1,15):
        g,s=divmod(a,t)
        h=gcd(a,t); t0=t//h; s0=s//h
        ds=[d for d in range(1,h+1) if h%d==0]
        fs=[Poly(cyclotomic_poly(2*d,2**s0*v**t0),v) for d in ds]
        assert all(f.is_irreducible and f.TC()==1 for f in fs)
        assert prod(fs,start=Poly(1,v))==Poly(2**s*v**t+1,v)
        for d,f in zip(ds,fs):
            assert f.eval(2**g)==cyclotomic_poly(2*d,2**(a//h))
        n_irred+=len(fs); n_fact+=1
        for p in factorint(2**a+1):
            if n_order(2,p)==2*a:
                assert fs[-1].eval(2**g)%p==0
                # no pure word of height <2a can contain this prime
                assert all(pow(2,H,p)!=1 for H in range(1,2*a))
                n_prim+=1
print("cyclotomic factorizations:",n_fact,"irreducible factors:",n_irred,"primitive-packet divisibility:",n_prim)

# Visible denominator and positive growth assertions for synthetic compressed trees.
# q assignments model an approximation, not actual H2 source equality.
# Tree nodes are leaf/base (m,q,children) or block (word[(m,q)], repeat,qU, child).
def v2odd(x):
    d=Fraction(x).denominator
    while d%2==0:d//=2
    return d
def evalnode(node,z):
    if node[0]=="row":
        _,m,q,kids=node
        return m*z**q*prod(evalnode(x,z) for x in kids)-1
    _,word,k,qU,kid=node
    M=prod(m*z**q for m,q in word)
    V=0; actual_M=1
    for m,q in word: V=m*z**q*V+1;actual_M*=m
    U=actual_M**k*z**qU
    if M==1: raise ZeroDivisionError
    return U*(evalnode(kid,z)-V/(M-1))+V/(M-1)
def visible(node):
    if node[0]=="row":
        _,m,q,kids=node
        return 1 if q else prod(visible(x) for x in kids)
    _,word,k,qU,kid=node
    if not qU:return visible(kid)
    if any(q for m,q in word):return 1
    M=prod(m for m,q in word); V=0
    for m,q in word:V=m*V+1
    return (M-1)//gcd(V,M-1)
def make(depth):
    if depth==0 or R.random()<.45:
        m=R.choice([8,20,32,50,128])
        q=R.randrange(0,3)
        return ("row",m,q,[make(depth-1) for j in range(R.randrange(3))] if depth else [])
    period=R.randrange(1,5); qU=R.randrange(3)
    word=[(R.choice([2,8,20,50]),R.randrange(0,2) if qU else 0) for _ in range(period)]
    return ("block",word,R.randrange(1,5),qU,make(depth-1))
n_vis=n_nontriv=0
for _ in range(2000):
    n=make(4); z=Fraction(0)
    f=evalnode(n,z); G=visible(n)
    assert G % v2odd(f)==0
    n_vis+=1; n_nontriv+=G>1
print("visible denominator controls:",n_vis,"nontrivial possible denominators:",n_nontriv)

# Weighted dormant-word repeat allocation in the exact approximation error model.
n_rep=0
for A in range(4,51):
    for q in range(1,20):
        # H scaled by t/a, any positive rational <1/A; block scale kH within 1/A of q
        H=Fraction(1,A+R.randrange(1,30))
        k=round(q/H)
        if abs(k*H-q)<Fraction(1,A):
            assert k>=A*q
            n_rep+=1
print("dormant repetition allocation:",n_rep)
# Exact cross-order implications for actual prime factors of binary numerators.
n_ordercheck=0
for a in range(3,34,2):
    for p in factorint(2**a+1):
        if p==5 or n_order(2,p)!=2*a:continue
        n=int(n_order(5,p)); lam=n//gcd(n,2*a)
        for H in range(1,a):
            for W in range(1,35):
                if pow(2,H,p)*pow(5,W,p)%p==1:
                    assert W%lam==0
                    assert n//gcd(n,W)==2*a//gcd(2*a,H)
                    n_ordercheck+=1
print("mixed-word exact order controls:",n_ordercheck)
print("PASS (finite arithmetic regressions only)")
