from fractions import Fraction as F
from math import gcd, prod
from itertools import product
def s(n):
    n=F(n)
    def f(x):
        v=1
        for p in (2,5):
            while x%p==0:
                x//=p
                v*=p
        return v
    return F(f(n.numerator),f(n.denominator))
def v(n,p):
    n=F(n)
    a,b=n.numerator,n.denominator
    z=0
    while a%p==0: a//=p; z+=1
    while b%p==0: b//=p; z-=1
    return z
def block(word,q,k):
    M=prod(word)
    V=0
    for m in word: V=m*V+1
    d=gcd(V,M-1); G=(M-1)//d; U=V//d; C=G*q-U
    top=F(C*M**k+U,G)
    assert top.denominator==1
    p=int(top)
    T=F(U,C*M**k)
    mu=M**k*s(C)/s(G)
    assert 1+T==F(G*p,C*M**k)
    assert mu>M**(k-1)
    if p%2 and p%5:
        assert s(1+T)==1/mu
        assert v(1+T,2)<0
    for b in range(len(word)):
        pre=prod(word[:b])
        x=q
        for m in word[:b]: x=m*x-1
        assert pre*q<=F(7,6)*x
        assert pre*s(C)/s(G)<=F(7,6)*G/s(G)*x
    return M,G,C,p,T,mu
rows=[]
for t in range(1,4):
    for word in product((2,8,20,50),repeat=t):
        for q in (7,13,19,31,37):
            for k in (2,3,4):
                B=block(word,q,k)
                if B[3]%5: rows.append(B)
# Repeated block transport algebra for synthetic smooth ratios, no assumption of actual zero.
count=0
for a,b in zip(rows, reversed(rows)):
    Ma,Ga,Ca,pa,Ta,mua=a
    Mb,Gb,Cb,pb,Tb,mub=b
    ratio=(1+Ta)/(1+Tb)
    assert s(ratio)==mub/mua
    # exact cancellation when the ratio's smooth part is interpreted as D_D
    for pre in (1,Mb):
        remaining=mub*s(Gb)/s(Cb)/pre
        other=s(ratio)/remaining
        assert other*mua==pre*s(Cb)/s(Gb)
    count+=1
# Witness that v5(mu) can be negative (pure period M=16, G=15 for some words).
assert s(F(2**4,5))==F(16,5)
print("PASS",len(rows),"synthetic affine-block smooth-valuation/ancestry inequalities")
print("PASS",count,"exact paired transport cancellations")
print("LIMIT synthetic control labels need not be primes; not actual UPNs or proof of absolute cap")
