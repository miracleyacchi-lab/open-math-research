"""Exact arithmetic regression; no finite test proves H2 or finds H2 solutions."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt
import json

def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))

def v5(n):
    k=0
    while n%5==0: n//=5; k+=1
    return k

def divs(n):
    return [d for d in range(1,n+1) if n%d==0]

counts={}
# Abstract divisor-axis reduction under the proved divisor condition.
n=0
for u in range(5,250,2):
    for v in range(u+2,3*u,2):
        if any(u%d for d in divs(v) if d<=u): continue
        p=next(d for d in divs(v) if prime(d))
        z=v
        while z%p==0: z//=p
        assert z==1
        n+=1
counts['axis_profiles']=n
# All small odd intercepts for a putative unattached second root, under necessary bounds.
n=0
for a in range(2,11):
    for d in range(1,a):
        for h2 in range(a+1,a+d):
            h1=a+d-h2
            for T in range(1,2**h1,2):
                for D in range(1,2**(h2-a),2):
                    assert 0<1+T*D<2**a and (1+T*D)%2**a
                    n+=1
counts['unattached_root_controls']=n
# One-leaf signed branch identity with small integral arm intercepts.
n=0
for C,a,h,u,v,w in product((3,5,17),range(2,7),range(3,8),range(1,4),range(3),range(3)):
    if h<=a: continue
    A,B,G=2**v,2**w,2**u
    for D1,E,D3 in product(range(A),range(B,2*B),range(1,G)):
        T=A-C*D1
        lhs=G*(A*2**a+T)*(B*2**h-E)-C*D3-2**(a+h+u+v+w)
        rhs=G*B*T*2**h-G*A*E*2**a-G*E*T-C*D3
        R=1+G*E*T+C*D3
        assert lhs==rhs and abs(R)<3*C*A*B*G
        if R==0: assert G*B*T*2**h-G*A*E*2**a!=0
        n+=1
counts['one_leaf_expansions']=n
# Signed factor identities and impossible endpoint ratios, including composite q controls.
n=0
for q in range(15,58,2):
    L=lambda q,s: 2**q+s*2**((q+1)//2)+1
    assert L(q,1)*L(q,-1)==2**(2*q)+1 and gcd(L(q,1),L(q,-1))==1
    for r in range(q+2,82,2):
        for s,t,c0,c1 in product((-1,1),(-1,1),(1,5),(1,5)):
            P=F(L(q,s),c0); Q=F(L(r,t),c1)
            if P.denominator!=1 or Q.denominator!=1: continue
            assert P>100 and F(99,100)<F(L(q,s),2**q)<F(101,100)
            # If 2^H P-D=Q with 0<D<2^H, then Q/P<2^H<Q/(P-1).
            H=max(1,(Q/P).numerator.bit_length()-(Q/P).denominator.bit_length()-1)
            while 2**H<=Q/P: H+=1
            assert 2**H>=Q/(P-1)
            n+=1
counts['signed_endpoint_pairs']=n
# Prior forced pure word, exact affine and quotient identity.
n=0
for b,s,t in product((1,2,4,8,16),range(5,20,2),range(7,30,2)):
    if t<=s: continue
    C=2**b+1; p=(2**(b*s)+1)//C
    for j in range((t-s)//2):
        for h in [b+1]+[1]*(b-1): p=2**h*p-1
        assert p==(2**(b*(s+2*(j+1)))+1)//C
    n+=1
counts['forced_word_profiles']=n
# Finite geometric expansion (exact). Infinite formula proved by convergence.
n=0
for R in ((7,), (7,11),(11,13,17)):
    K=lambda q:F(q-1,q-2)
    for cap in range(1,6):
        direct=F(0)
        for exps in product(range(cap+1),repeat=len(R)):
            term=F(1)
            for q,e in zip(R,exps):
                if e: term*=K(q)/q**e
            direct+=term
        factored=F(1); infinite=F(1)
        for q in R:
            factored*=1+K(q)*sum((F(1,q**j) for j in range(1,cap+1)),F(0))
            infinite*=1+K(q)/(q-1)
        assert direct==factored<infinite
        n+=1
counts['geometric_profiles']=n
# Known exact E controls with e=1, NOT in assigned H2.
for a,e,P in [(2,1,[3]),(6,1,[3,7,13])]:
    left=(2**a+1)*(5**e+1); right=2**(a+1)*5**e
    for p in P: left*=p+1;right*=p
    assert left==right and all(prime(p) for p in P)
counts['known_E_controls_outside_H2']=2
print(json.dumps(counts,sort_keys=True,indent=2))
