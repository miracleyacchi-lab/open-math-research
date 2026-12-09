"""Independent integer-only enumeration of small prime blocks with exact endpoints."""
from math import gcd,isqrt
from fractions import Fraction
from itertools import product
from collections import Counter

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def ceil_log(x,b):
    i=0
    while x>1:x=(x+b-1)//b;i+=1
    return i

def fib(i):
    F=[0,1]
    while len(F)<=i:F.append(F[-1]+F[-2])
    return F[i]

# Independent enumeration of a bounded alphabet; no random generator, no Fraction recurrence.
counts=Counter()
for b in (2,3,5,7):
  for k in range(1,5):
    for d in range(1,min(24,b**k)):
      if gcd(d,b)!=1:continue
      q=b**k+d
      def walk(Q,K,last,labels):
        m=len(labels)
        if m:
          for u,v in ((0,1),(1,4),(1,2),(41,500)):
            D=1;de=Q-b**K
            # Test fixed small D, rather than compute the minimum D.
            for D in (1,2,4,16):
              if de**v>D**v*b**(u*K):continue
              C=max(2,ceil_log(4*m,b)+1)
              assert (v-u)*K<=v*(ceil_log(2*D,b)+fib(m+2)*(k+2*C)-2*C)
              counts['good_endpoints']+=1
          counts['histories']+=1
        if m==3:return
        for h in range(0 if b!=2 else 1,5):
          for M in range(1, min(Q,30)+1):
            if Q%M:continue
            p=b**h*M-1
            if p<=last or p==b or p%2==0 or not prime(p) or q%p==0:continue
            Q1=Q//M*p;K1=K+h
            if not b**K1<Q1<2*b**K1:continue
            walk(Q1,K1,p,labels+(p,))
      walk(q,k,1,())
# Separate exact checks on the margin inequalities, using rational cross-products.
for a,e,m,t,nested in ((82,50,3,447,1),(75,6,4,649,1),(82,230,3,447,0),(82,100,4,715,0)):
    alpha=Fraction(a,1000);eps=Fraction(e,1000);B=Fraction(a*1000+1,10**6);bound=Fraction(t,1000);K=10**7
    assert alpha*(fib(m+2)+Fraction(10*fib(m+2)+3,K))/(1-alpha)+Fraction(1,K)<bound
    assert 1-B-Fraction(2,K)>bound
    if nested:
        theta=B+2*eps
        assert (m*(m-1)//2+2)*theta+Fraction(2*m*(m-1)+2*(m-1)+ceil_log(m,2)+1,K)<1
        assert 1-m*theta-Fraction(4*m,K)>bound
    else:assert max(eps+bound,B)+Fraction(1,K)<1-B-eps
    counts['margins']+=1
# Finite product bound used in the moving-base reciprocal-tail proof.
pr=[3,5,7,11,13,17,19,23]
for mask in product((0,1),repeat=len(pr)):
    R=[p for p,x in zip(pr,mask) if x];u=sum((Fraction(1,p-1) for p in R),Fraction(0));P=Fraction(1)
    for p in R:P*=Fraction(p,p-1)
    if u<=Fraction(1,2):
        assert P-1<=2*u;counts['tail_product']+=1
# Exact independent cross-multiplication of all eligibility inequalities.
b=Fraction(65001,10**6);l=Fraction(395,1000);K=10**7
assert Fraction(65,1000)*(8+Fraction(83,K))/Fraction(935,1000)+Fraction(1,K)<Fraction(557,1000)
assert Fraction(557,1000)<1-l-Fraction(1,K)
assert 1-l-2*b>Fraction(2,K)
assert l+2*b+Fraction(14,K)<1
assert (2-b)*l+3*b-b*b+Fraction(2,K)<1
assert l*(3-b-l)>1+Fraction(1,K)
counts['eligibility_margins']+=6
print(dict(sorted(counts.items())))
