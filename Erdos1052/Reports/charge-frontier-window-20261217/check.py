from fractions import Fraction as F
from math import prod, isqrt
import random

def fac(n):
    d={}; p=2
    while p*p<=n:
        while n%p==0: d[p]=d.get(p,0)+1; n//=p
        p+=1 if p==2 else 2
    if n>1:d[n]=d.get(n,0)+1
    return d

def prime(n):return n>1 and all(n%i for i in range(2,isqrt(n)+1))

def verify(P, C, w, A):
    # P = ordinary labels, C = child sets, w = odd charge multiplicities.
    ps=sorted(P); r=set(); f=F(1); count=0
    T=F(A+1,A)*prod(F(p+1,p) for p in ps)
    for i,q in enumerate(ps):
        g=T/f-1; W=sum(w[p] for p in ps[i:]); c=len(r)+W
        if 0<g<=1:
            assert 1<q*g<=4*c+10
            # Independent check of inverse deficit by exact product and cross multiplication.
            gap=1-F(A,A+1)*prod(F(p,p+1) for p in ps[i:])
            assert gap==g/(1+g)
            assert gap*q<=2*c+5
            count+=1
        assert set(C[q])<=r
        r.difference_update(C[q]);r.add(q);f*=F(q+1,q)
    return count

# Actual known example. Source closure via exact factorization.
n=146361946186458562560000
f=fac(n); a=f[2]; S={p for p,e in f.items() if p>2 and e>=2}; P={p for p,e in f.items() if p>2 and e==1}
assert prod(p**e+1 for p,e in f.items())==2*n
C={p:set(fac(p+1))&P for p in P}; w={p:sum(v for q,v in fac(p+1).items() if q in S) for p in P}
D=set(fac(2**a+1))&P
while True:
    D1=D|set().union(*(C[p] for p in D))
    if D1==D:break
    D=D1
print('actual binary prefixes',verify(D,C,w,2**a))
# Synthetic admissible forests (not UPNs), independent trial division primality.
rng=random.Random(1052); cases=0; rows=0
for _ in range(100):
    P=set(); roots=set(); C={}; w={}
    for _ in range(80):
        ch=set(rng.sample(sorted(roots),rng.randrange(min(2,len(roots))+1)))
        h=rng.randrange(1,9); v=rng.randrange(3); p=2**h*5**v*prod(ch)-1
        if p>10**8 or p in P or p in (2,5) or not prime(p):continue
        assert set(fac(p+1))-{2,5}==ch
        P.add(p); C[p]=ch; w[p]=v; roots-=ch; roots.add(p)
    if P:
        rows+=verify(P,C,w,max(P)+1);cases+=1
print('synthetic forests',cases,'eligible prefixes',rows,'PASS')
# Candidate count: for fixed multiplier odd part and children, powers of 2
# in (1/g, K/g+1] have at most 1+floor(log2(K+1)) choices.
checks=0
for d in range(1,65):
    for k in range(d.bit_length(),12):
        g=F(d,2**k)
        for c in range(10):
            K=4*c+10
            for j in (1,3,15,105):
                hs=[h for h in range(1,30) if 1/g<2**h*j-1<=K/g]
                assert len(hs)<=1+(K+1).bit_length()-1
                checks+=1
print('candidate window checks',checks,'PASS')
