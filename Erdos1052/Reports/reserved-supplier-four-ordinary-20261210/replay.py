from math import isqrt,prod
from functools import cmp_to_key
M=100000;K=101**3;P=(3,5,7,13);F0={p:1 for p in P};T=lambda a:(2**(a+1),2**a+1)
PS=[p for p in range(3,M+1,2) if all(p%d for d in range(3,isqrt(p)+1,2))]
def v(n,p):
 t=0
 while n%p==0:n//=p;t+=1
 return t
def pair(E):
 A=[p**e for p,e in E.items()];return 2*M*prod(t+1 for t in A),(2*M-1)*prod(A)
def less(x,y):return x[0]*y[1]<y[0]*x[1]
def show(x):return (x[0]*10**12+x[1]-1)//x[1]
def bound(F,res=False,lower=None):
 lower=lower or {};nums=[p**e+1 for p,e in F.items()]
 def count(q):return int(res and q==5)+sum(v(n,q) for n in nums)
 cap={q:e-count(q) for q,e in F.items()}
 if any(x<0 for x in cap.values()):return (0,1)
 E={}
 for p in PS:
  if p in F:E[p]=F[p];continue
  s=max(2,count(p),lower.get(p,2))
  E[p]=next((e for e in range(s,9) if all(v(p**e+1,q)<=b for q,b in cap.items())),max(9,s))
 free=set(E)-set(F)
 for q,b in sorted(cap.items()):
  if b==0:continue
  group=[p for p in free if (p**E[p]+1)%q==0]
  def cmp(p,r):
   u=p*(p**E[p]+1)*(r**(E[r]+1)+1);w=r*(r**E[r]+1)*(p**(E[p]+1)+1)
   return (w>u)-(w<u)
  group.sort(key=cmp_to_key(cmp))
  free.difference_update(group)
  for p in group[b:]:E[p]+=1
 return pair(E)
def extra(x):return (x[0]*(K+1),x[1]*K)
R=pair({p:2 for p in PS})
for B in ((3,5,7),(3,5,7,17),(3,5,11,13)):
 assert less((R[0]*prod(p*(p+1) for p in B),R[1]*prod(p*p+1 for p in B)),T(8))
assert less(bound(F0,False,{11:3}),T(8))
F={**F0,11:2};forced=(19,29,31,41,59,61,71,79,89,101)
for p in forced:
 x=extra(bound(F,True,{p:3}));assert less(x,T(20));print('force',p,show(x))
x=extra(bound({**F,**{p:2 for p in forced}},True));assert less(x,T(20));print('large supplier cap',show(x))
# Reverse enumeration by exponent, independently of the primary loop.
small=[]
for e in range(3,K.bit_length()):
 for p in PS:
  if p**e>=K:break
  if p not in F and v(p**e+1,5)==1 and all(v(p**e+1,q)==0 for q in (3,7)):small.append((p,e))
assert small==[(79,3)]
x=bound({**F,79:3});assert less(x,T(20));print('small non-square supplier cap',show(x))
def cap_profile(profile):
 A=[p for p in P]+[p**e for p,e in profile];return prod(t+1 for t in A),prod(A)
assert less(cap_profile([(11,2),(61,2)]),T(8))
for E in ({11:2,17:3,241:2,61:2,19:2,23:2},{11:2,17:2,241:2,61:2,29:3,19:2},{11:2,17:2,241:2,61:2,29:2,421:2}):assert less(cap_profile(list(E.items())),T(12))
print('INDEPENDENT EXACT PASS',len(PS))
