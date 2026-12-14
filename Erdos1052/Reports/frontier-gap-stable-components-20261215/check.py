from fractions import Fraction as F
from math import comb, prod
from itertools import product

def C(r,k):return 4*comb(k+r,r+1)+16*sum(comb(k+r+1,t) for t in range(r+1))+2*r
# Independent finite geometric prefix below its exact infinite closed sum.
n=0
for r in range(7):
 for k in range(1,31):
  s=sum(F(comb(k+j+r+1,r),2**j) for j in range(100))
  total=2*sum(comb(k+r+1,t) for t in range(r+1))
  assert s<total and total-s<F(1,10**12);n+=1
# Exponent tuples and shell uniqueness, using actual products, not UPNs.
ns=0
for R in ((),(3,),(5,),(3,5),(5,7,11)):
 r=len(R)
 for k in range(1,10):
  B=2**k; vals=[2**h*prod(q**w for q,w in zip(R,ws)) for h in range(1,k+5) for ws in product(range(k+4),repeat=r)]
  assert len(vals)==len(set(vals))
  assert sum(x<=B for x in vals)<=comb(k+r,r+1)
  for j in range(3):
   assert sum(B*2**j<x<=B*2**(j+1) for x in vals)<=comb(k+j+r+1,r);ns+=1
# Gap polynomial, compare via bit lengths to avoid huge powers.
for k in range(1,1001):
 d=k*(comb(k+1,2)+1);m=2*d+16
 assert C(1,k)==2*k*k+18*k+50
 assert (C(1,m)+2).bit_length()<=m-d
 assert m==k**3+k*k+2*k+16
# Exact checks on the five known UPN, not a search.
cases=[(1,[(3,1)]),(2,[(3,1),(5,1)]),(1,[(3,2),(5,1)]),(6,[(3,1),(5,1),(7,1),(13,1)]),(18,[(3,1),(5,4),(7,1),(11,1),(13,1),(19,1),(37,1),(79,1),(109,1),(157,1),(313,1)])]
nf=0
for a,odd in cases:
 f=prod(1+F(1,p**e) for p,e in odd);assert f*(1+F(1,2**a))==2
 r=sum(e>1 for p,e in odd)
 for k in range(1,20):
  B=2**k;P=[p for p,e in odd if e==1 and p<=B]
  roots=[p for p in P if not any((q+1)%p==0 for q in P)]
  D=prod(roots)*prod(p**e for p,e in odd if e>1 and p**e<=B)
  fB=prod(1+F(1,p**e) for p,e in odd if p**e<=B)
  assert D%F(fB).denominator==0 and 0<=f-fB<=F(C(r,k),B)
  assert 2-fB>=F(1,D);nf+=1
print('shell sums',n,'shell counts',ns,'gap',1000,'actual frontier cuts',nf,'PASS')
