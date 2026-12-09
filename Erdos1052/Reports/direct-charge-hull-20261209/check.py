from fractions import Fraction as F
from math import gcd,lcm,isqrt
from functools import lru_cache
from collections import Counter

def fac(n):
    r={};d=2
    while d*d<=n:
        if n%d==0:
            c=0
            while n%d==0:n//=d;c+=1
            r[d]=c
        d=3 if d==2 else d+2
    if n>1:r[n]=1
    return r

def order2(p):
    x=2%p;k=1
    while x!=1:x=x*2%p;k+=1
    return k

def closure(n,special):
    f=fac(n);roots=[p for p in f if p not in special and p!=2]; count=Counter({p:f[p] for p in roots}); done=set();stack=roots[:]
    while stack:
        p=stack.pop()
        if p in done:continue
        done.add(p)
        for q,c in fac(p+1).items():
            if q not in special and q!=2:count[q]+=c;stack.append(q)
    if any(c!=1 for c in count.values()):return None
    return done,roots

def abundance(P):
    z=F(1)
    for p in P:z*=F(p+1,p)
    return z

counts=Counter();good=[];empty=[]
for a in range(1,41):
    out=closure(2**a+1,{5})
    if out is None:continue
    P,R=out
    if abundance(P)>=2:continue
    charged=[r for r in R if any((p+1)%5==0 for p in closure(r,{5})[0])]
    counts['local_binary_sources']+=1
    if charged:
        g=lcm(*(order2(r)//2 for r in charged));assert g==a,(a,g,charged);counts['nonempty_hull']+=1
    else:assert a in {1,2,6,10};empty.append(a)
    good.append((a,set(charged)))
for a,R in good:
    for b,S in good:
        if (a&-a)!=(b&-b):continue
        d=gcd(a,b);assert d in {1,2,6,10} if not R&S else d==lcm(*(order2(r)//2 for r in R&S));counts['gcd']+=1
assert empty==[1,2,6,10]
assert pow(2,10,41)==40 and pow(2,50,101)==100 and (41+1)%3==(101+1)%3==0
for m in range(6,1001,4):
    if m%5==0:continue
    x=F(1,2**m);f=(1+x**5)/(1+x)
    assert F(64,65)<f<1 and F(5,4)/f<F(325,256)<F(64,41)
    assert pow(2,5*m,41)==40 and pow(2,m,41)!=40
    counts['direct5_obstruction']+=1
assert closure(205,{5})==({3,7,41},[41]) and abundance({3,7,41})==F(64,41)
for q in range(3,202,2):
    if len(fac(q))!=1 or list(fac(q).values())!=[1]:continue
    B=(2*q-1).bit_length()+(32*q+1).bit_length()-1
    for m in range(1,80):
        if 2**m<2*q:continue
        f=(1+F(1,2**(m*q)))/(1+F(1,2**m))
        for j in range(-1,(2*q).bit_length()+2):
            r=F(q,2**j) if j>=0 else F(q*2**(-j))
            if f<=r<2*f:
                assert r>=1+F(1,q) and r/f>1+F(1,q);counts['direct_q_phase']+=1
        assert 1/(1-F(1,4*q))<1+F(1,q)
    assert B>0
# Actual known UPN controls, including repeated odd 3 rather than 5.
for a,rep,ordinary in [(1,{3:2},{5}),(18,{5:4},{3,7,11,13,19,37,79,109,157,313})]:
    from math import prod
    assert (2**a+1)*prod(q**k+1 for q,k in rep.items())*prod(p+1 for p in ordinary)==2**(a+1)*prod(q**k for q,k in rep.items())*prod(ordinary)
    P,roots=closure(2**a+1,set(rep));C=[p for p in roots if any(any((v+1)%q==0 for q in rep) for v in closure(p,set(rep))[0])];D=[q for q in rep if (2**a+1)%q==0]
    g=lcm(*(order2(p)//2 for p in C+D));assert a%g==0 and (a//g)%2==1
    bound=max(g,7)*prod(q**((2*q-1).bit_length()+(32*q+1).bit_length()-1) for q in D);assert a<=bound;counts['general_known_UPN']+=1
print('PASS',dict(sorted(counts.items())), 'empty=',empty)
