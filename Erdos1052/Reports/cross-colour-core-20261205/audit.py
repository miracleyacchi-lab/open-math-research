from fractions import Fraction as F
from itertools import combinations
from math import prod,isqrt
from functools import lru_cache
from sympy import factorint
import json

@lru_cache(None)
def fac(n): return {int(p):int(e) for p,e in factorint(n).items()}
def val(n,p):
    k=0
    while n%p==0: k+=1;n//=p
    return k

def tree(p,seen):
    if p in seen: raise ValueError('duplicate')
    seen.add(p)
    for q,e in fac(p+1).items():
        if q in (2,5):continue
        if e!=1:raise ValueError('repeat')
        tree(q,seen)
def f(S):return prod((F(p+1,p) for p in S),start=F(1))
def charge(S):return sum(val(p+1,2) for p in S),sum(val(p+1,5) for p in S)
def closure(R):
    seen=set()
    for p in R:tree(p,seen)
    return seen

def source(b,n):
    roots=fac(b**n+1)
    if any(e!=1 for p,e in roots.items() if p not in (2,5)):raise ValueError('repeat root')
    S=closure([p for p in roots if p not in (2,5)])
    if f(S)>=2:raise ValueError('abundance')
    H,W=charge(S)
    if b==2:
        X=val(2**n+1,5)+W;Y=n-H
        assert (1+F(1,2**n))*f(S)==F(5**X,1)*F(2)**(-Y)
    else:
        X=n-W;Y=H
        assert (1+F(1,5**n))*f(S)==F(2**(1+Y))*F(5)**(-X)
    return S,X,Y

def exterior(S,I):
    A={p for p in S-I if closure([p])&I}
    C=S-I-A
    assert all(closure([p])<=C for p in C)
    return A,C

def ht(S):
    h,w=charge(S)
    return 2**h*5**w

def check(a,e,d,g,front):
    S,X,Y=d;T,Xp,Yp=g
    I=closure(front);assert I<=S&T
    A,C=exterior(S,I);B,D=exterior(T,I)
    V=f(C)/f(D);u=1+Y+Yp;v=X+Xp
    assert u>0 and v>0
    L=F(2)**u*F(5)**(-v)*V
    assert L==F(1+F(1,5**e),1+F(1,2**a))*f(B)/f(A)
    assert L!=1
    assert max(V.numerator,V.denominator)<=ht(C)*ht(D)
    r=min(front);b=r.bit_length()-1
    tail=F(2*(b+1)**2+4,2**b)
    for anc in [A,B]:
        assert all(p>r for p in anc)
        assert sum((F(1,p) for p in anc),F(0))<=tail
    assert max(F(1,2**a),F(1,5**e))<=F(1,2**b)
    return (len(front),b)

def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def order(a,m):
    z=a%m;k=1
    while z!=1:z=z*a%m;k+=1
    return k

counts={'prime_certificates':0,'order_certificates':0,'local_sources':0,'cross_pairs':0,'core_checks':0,'multi_frontier_checks':0,'actual_balance_checks':0,'actual_cross_core_checks':0,'tail_polynomial_checks':0,'smooth_injectivity_checks':0}
for p in (11489,257):assert prime(p);counts['prime_certificates']+=1
for a,m,k in [(2,11489,5744),(5,257,256),(5,128,32),(5,256,64)]:assert order(a,m)==k;counts['order_certificates']+=1
assert (5**8+1)%11489==0 and (2**8+1)%257==0
assert 2**7==5**3+3
for b in range(32,300):
    assert (2*(b+1)**2+5)**2<=2**b
    counts['tail_polynomial_checks']+=1
# Independent finite test of injectivity modulo 2,5, even without closure.
P=[3,7,11,13,17,19,23]
sets=[{p for i,p in enumerate(P) if mask>>i&1} for mask in range(1<<len(P))]
def strip(n):
    for p in (2,5):
        while n%p==0:n//=p
    return n
for i,S in enumerate(sets):
    for T in sets[i:]:
        z=f(S)/f(T);assert (strip(z.numerator)==strip(z.denominator)==1)==(S==T)
        counts['smooth_injectivity_checks']+=1
D={};G={}
for b,d in [(2,D),(5,G)]:
    for n in range(1,37):
        try:r=source(b,n)
        except ValueError:continue
        d[n]=r;counts['local_sources']+=1
for a,d in D.items():
    for e,g in G.items():
        if 1+d[2]+g[2]<=0 or d[1]+g[1]<=0:continue
        common=d[0]&g[0]
        if not common:continue
        counts['cross_pairs']+=1
        for k in range(1,min(3,len(common))+1):
            for front in combinations(sorted(common),k):
                try:I=closure(front)
                except ValueError:continue
                check(a,e,d,g,front);counts['core_checks']+=1
                counts['multi_frontier_checks']+=k>1
actual=[]
for n in (60,87360,146361946186458562560000):
    fs=fac(n);a=fs[2];e=fs[5];P={p for p in fs if p not in (2,5)}
    assert all(fs[p]==1 for p in P)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2*n
    d=source(2,a);g=source(5,e)
    assert d[0]|g[0]==P and not d[0]&g[0] and d[1:]==g[1:]
    actual.append((a,e,d,g));counts['actual_balance_checks']+=1
for a,_,d,_ in actual:
    for _,e,_,g in actual:
        for r in d[0]&g[0]:
            check(a,e,d,g,(r,));counts['actual_cross_core_checks']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
