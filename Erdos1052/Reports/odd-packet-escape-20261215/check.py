"""Exact rational checks for odd packet charge theorem and ray digit lemma.
The proof covers all indices; finite controls are not a proof by exponent search."""
from fractions import Fraction as F
from math import prod, gcd
from itertools import product

def u(p): return F(p+1,p-1)
def f(p): return F(p+1,p)
E7=f(7)*f(13)*f(103)*u(823)
E31=f(31)*f(61)*u(487)
E127=f(127)*u(1015)
assert E7==F(512,411) and E31==F(256,243) and E127==F(512,507)
assert max(f(7)*u(55),f(7)*f(13)*u(181))<E7
assert f(31)*u(247)<E31
assert 25%5==0 and 205%5==0 and 121%11==0 and 253%11==0
assert 2047==23*89
cap=E7*E31*E127*F(3072,3071)
assert cap==F(68719476736,51833987127)<F(4,3)
eta=F(1,4096); t=1-eta
assert F(3,2)*t>1 and F(2,3)*t>F(5,8)
assert F(2,3)/t<1 and F(3,2)*t>F(5,4)
assert F(4,3)*t>cap and F(3,2)*t>cap
assert F(5,3)*t>F(3,2) and F(15,8)*t>F(3,2)

# Exact universal inequalities used on 0<x<=1/8:
# S < 2x^3, (1+x)(1-2x^3)>1, (1+x)/(1-2x^3)<4/3,
# (1+x)(1-2x^3)(1-2x/3)>1; the latter follows from
# 1/3 - 2x/3 - 2x^2 - 2x^3 > 0.
x=F(1,8)
assert x*x/(1-x*x)<1
assert 1-2*x*x-2*x**3>0
assert (1+x)/(1-2*x**3)<F(4,3)
assert F(1,3)-2*x/3-2*x*x-2*x**3>0
assert 2*x<1
print("pure cap exact:",cap)
print("squarefree W=0,1 exclusions: all exact")

def normalize(s):
    while s>=2:s/=2
    while s<1:s*=2
    return s
for K in (15,32,100):
    vals=[normalize(F(5**w)/lam) for w in range(1,K+1) for lam in (F(1),F(3,2),F(2,3))]
    assert max(vals)/2<t and min(vals)*t>1
    B=min(vals)*t
    n=0
    while B**(n+1)<F(3,2):n+=1
    assert B**(n+1)>=F(3,2)
    print("low-charge count:",K,"rho",B,"count",n,"=> X >=",K+1,"* N -",K*n)

# Exact rational digit prime-return check. For each positive odd r/d <=1
# with d odd and test starting prime p, the digit at the return J is 1
# and the affine label at that digit is a nontrivial multiple of p.
tests=0
for d in range(1,32,2):
    for r in range(1,d+1,2):
        if gcd(r,d)!=1:continue
        for p in (7,13,19,31,37):
            mod=d*p; v=2%mod; J=1
            while v!=1:v=(2*v)%mod; J+=1
            T=(2**J-1)*r//d
            assert (2**J-1)*r%d==0
            assert T%2==1 and T%p==0
            label=2**J*p-T
            assert label%p==0 and label>p
            # For r=d=1 use the all-ones nonterminating representation.
            if r<d:assert (2**J*r)//d==T
            tests+=1
print("rational prime-return controls:",tests)

# Exact Mobius normalization identity (small odd indices), independent test.
def ds(n):return [d for d in range(1,n+1) if n%d==0]
def mu(n):
    ans=1
    for p in range(2,n+1):
        if n%p:continue
        n//=p;ans=-ans
        if n%p==0:return 0
        if n==1:return ans
    return ans
count=0
for d in range(1,151,2):
    E=sum(gcd(k,d)==1 for k in range(1,d+1))
    # use exponent signed products so exact integer even when intermediate fractions
    Q=prod(F(2**k+1)**mu(d//k) for k in ds(d))
    norm=prod((1+F(1,2**k))**mu(d//k) for k in ds(d))
    assert Q.denominator==1 and Q/F(2**E)==norm
    assert Q.numerator%5!=0
    count+=1
print("cyclotomic identity controls:",count)
