from fractions import Fraction as F
from math import isqrt,prod
from functools import cache
B=16384; M=10**6
@cache
def prime(p):return p>1 and all(p%d for d in range(2,isqrt(p)+1))
@cache
def factors(n):
 out=[];d=2
 while d*d<=n:
  while n%d==0:out.append(d);n//=d
  d+=1
 if n>1:out.append(n)
 return out
Z=F(0)
for w in range(9):
 for h in range(1,21):
  p=(2**h)*(5**w)-1
  if B<p<=M and p%3==1 and prime(p):Z+=F(2,p-1)
Z+=F(72,M+1)+F(1,5**8)
assert Z<1
def solve(q=None):
 reserved={7,13} if q is None else {7,13,79,157,313}
 @cache
 def tree(p):
  if p in reserved or p==5 or not prime(p) or (p%3!=1 and p not in ((3,q) if q else ())):return None
  seen={p};children=[r for r in factors(p+1) if r not in (2,5)]; leaves=set()
  for r in children:
   a=tree(r)
   if a is None or seen&a[0]:return None
   seen.update(a[0]);leaves.update(a[1])
  if not children:leaves.add(p)
  return frozenset(seen),frozenset(leaves)
 items=[];leaves=set()
 for p in range(3,B+1,2):
  t=tree(p)
  if t is None:continue
  seen,l=t;leaves.update(l)
  m=max(2,(B+2+p-1)//p)
  while (p%3==1 and m%6!=2) or (p==q and m%6!=4):m+=1
  r=m*p-1
  assert r>B
  val=F(r+1,r-1)*prod(F(s+1,s) for s in seen)
  items.append((l,val,q in seen))
 @cache
 def best(left):
  if not left:return F(1)
  l=min(left)
  return max([best(left-{l})]+[v*best(left-S) for S,v,yes in items if not yes and l in S and S<=left])
 L=frozenset(leaves)
 cap=best(L) if q is None else max((v*best(L-S) for S,v,yes in items if yes),default=F(0))
 return cap/(1-Z)*F(16,13)*(1 if q is None else F(320,313))
R=solve(); assert R<F(1488,1000)
assert F(4,3)*R*F(513,511)<F(2)/((1+F(1,256))*(1+F(1,5**41)))
qset={q for q in range(7,512) if q%3==2 and prime(q) and solve(q)>=F(2)/((1+F(1,2**18))*(1+F(1,5**41)))}
assert qset=={11,23,29,47,59}
print('independent forest PASS',sorted(qset))
D=10**18
ps=[p for p in range(3,10001,2) if prime(p)]
def mul(x,n,d):return (x*n+d-1)//d
R=D
for p in ps:R=mul(R,p*p+1,p*p)
R=mul(R,10000,9999)
for S in [(3,5,7),(3,5,7,17),(3,5,11,13)]:
 z=R
 for p in S:z=mul(z,p*(p+1),p*p+1)
 assert 257*z<512*D
for mode in range(3):
 z=D
 for p in ps:
  if p in (3,5,7,13):e=1
  else:
   banned=(p==11 or (p%5 in (2,3) and p!=17)) if mode==0 else (p%5 in (2,3) or p%13 in (5,8))
   e=(4 if p%3==2 else 3) if banned else 2
  z=mul(z,p**e+1,p**e)
 z=mul(z,10000,9999)
 if mode==2:z=mul(z,109**2+1,109**2)
 a=[8,18,14][mode];assert (2**a+1)*z<2*2**a*D
 print('component mode',mode,'upper ceiling /10^9=',(z+10**9-1)//10**9)
assert [p for p in ps if p<109 and p not in (3,5,7,13) and p%13 in (5,8) and p%5 not in (2,3)]==[31]
print('independent general bounds PASS')
