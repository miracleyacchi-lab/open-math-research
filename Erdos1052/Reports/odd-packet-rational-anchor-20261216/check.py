from fractions import Fraction as F
from itertools import combinations
from math import prod
from sympy import divisors, factorint, mobius, totient
count=0
for q in (3,5,7,11):
 for G in (1,2,4):
  Q={}
  for k in range(1,36,2):
   Q[k]=(q**(G*k)+1)//prod(Q[j] for j in divisors(k) if j<k)
   rad=prod(factorint(k)); m=G*k//rad; x=F(1,q**m)
   f=F(Q[k],q**(G*int(totient(k))))
   assert f==prod((1+x**s)**int(mobius(rad//s)) for s in divisors(rad))
   assert abs(f-1)<=2*x and F(1,2)<f<2
   if k>1:
    r=min(factorint(k)); f0=(1+x)**int(mobius(rad))
    assert abs(f/f0-1)<=2*x**r
    for p in factorint(k):
     u=factorint(k)[p]; l=k//p**u
     def cq(b,i): return prod(F(b**j+1)**int(mobius(i//j)) for j in divisors(i))
     assert Q[k]==cq(q**(G*p**u),l)/cq(q**(G*p**(u-1)),l)
   count+=1
print('PACKET_IDENTITIES',count)
count=0; anchor=0
P=(3,7,11,13,17,19,23)
for n in range(5):
 for ps in combinations(P,n):
  f=prod(F(p+1,p) for p in ps)
  if f>=2:continue
  for H in range(max(1,n),max(1,n)+3):
   for j in range(H+1):
    R=F(2**H,5**j); D=R.denominator; C=4*H*D
    assert abs(f-R)>=F(1,2*D*C**(2**H-1));count+=1
    for m in (1,2,3):
     z=next(p for p in factorint(5**m+1) if p!=2)
     if any(p%z==0 or (p+1)%z==0 for p in ps):continue
     for eta in (-1,1):
      T=R*(1+F(1,5**m))**eta; D=T.denominator; C=4*H*D
      assert abs(f-T)>=F(1,2*D*C**(2**H-1));anchor+=1
print('RATIONAL_GAP',count,'ANCHOR_GAP',anchor)
count=0
for n in (90,146361946186458562560000):
 fac=factorint(n);q=next(p for p,e in fac.items() if p>2 and e>1); e=fac[q]
 P=set(fac)-{2,q}; Q=q**e+1; roots=set(factorint(Q))&P
 stack=list(roots); seen=set(); H=factorint(Q).get(2,0); W=0
 while stack:
  p=stack.pop();assert p not in seen;seen.add(p);z=factorint(p+1)
  H+=z.get(2,0);W+=z.get(q,0);stack+=list(set(z)&P)
 f=prod(F(p+1,p) for p in seen);assert f*F(Q,q**e)==F(2**H)*F(q)**(W-e)
 D=2**(H+1); C=4*H*D
 assert q**e<=8*D*C**(2**H-1); count+=1
print('ACTUAL_SINGLE_ODD_SOURCE_K1',count)
for H in range(1,101):
 assert 2*H+3<=2**(H+2) and 2*H+5<=2**(H+3)
print('CONSTANTS',100)
