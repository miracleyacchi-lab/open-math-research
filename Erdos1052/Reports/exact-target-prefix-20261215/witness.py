"""Independent trial-division replay of the exact rational relaxed witness."""
from fractions import Fraction as F
from math import prod,isqrt
from functools import lru_cache
B=10**7
M=B*B
roots=[4999,199999,204793,255847,639949,819157,1236979,1999957,2401513,2499997,2620927,2620951,3124999,3272239,3276799,3985999,4194271,5242807,7812499,9917059,9999511]
def factor(n):
    f={};q=2
    while q*q<=n:
        while n%q==0:f[q]=f.get(q,0)+1;n//=q
        q+=1 if q==2 else 2
    if n>1:f[n]=f.get(n,0)+1
    return f
@lru_cache(None)
def tree(p):
    assert 3<=p<=B and p!=5 and (p==3 or p%3==1)
    assert factor(p)=={p:1}
    v={p}
    for q,k in factor(p+1).items():
        if q in (2,5):continue
        assert k==1 and not v&tree(q)
        v|=tree(q)
    return frozenset(v)
forest=set()
for p in [3,313]+roots:
    assert not forest&tree(p);forest|=tree(p)
for p in [103,73,487,127,397,997,1279]:assert tree(p)<=forest
Ff=prod(F(q+1,q) for q in tree(313))
Fb=prod(F(q+1,q) for q in forest-tree(313))
assert Ff==F(320,313)
assert Fb*Ff<2
ps=[q for q in range(2,1001) if factor(q)=={q:1}]
ss=F(0);n=0;tested=0
v=1;w=0
while 2*v<=M+1:
    u=2*v;h=1
    while u<=M+1:
        if u>B+1 and (h+w)%2:
            tested+=1
            if not any((u-1)%q==0 for q in ps):
                ss+=F(2,u-2);n+=1
        h+=1;u*=2
    v*=5;w+=1
w=0
while 5**(w+1)<=M+1:w+=1
S=ss+F(2,M-1)*(2*(w+1)+F(5,4))
V=F(B+2,B)
cap=Fb*Ff*V**len(roots)/(1-S)
assert Fb*Ff<2<cap
lo=max(Fb,2*(1-S)/Ff)
hi=min(2/Ff,Fb*V**len(roots)/(1-S))
assert lo<hi
# Deliberately choose an interior rational subinterval with denominator 10^12.
def floor(x):return x.numerator//x.denominator
def ceil(x):return -floor(-x)
den=10**12
l=ceil(den*lo)+1;h=floor(den*hi)-1
assert l<h and lo<F(l,den)<F(h,den)<hi
print('PASS trial-division disjoint prefix witness',len(forest),'vertices',len(roots),'nonfixed components')
print('tail tested/survivors',tested,n,'ceil(1e12*S)',ceil(den*S))
print('prefix F outward on 1e12 grid',floor(den*Fb*Ff),ceil(den*Fb*Ff))
print('limit cap outward on 1e12 grid',floor(den*cap),ceil(den*cap))
print('strictly interior R interval on 1e12 grid',l,h)
print('This interval is a witness only for the relaxed abundance test, not for UPN existence.')
