from fractions import Fraction as F
from itertools import combinations
from math import isqrt,prod
from functools import lru_cache
B=65536; CUT=47
@lru_cache(None)
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
@lru_cache(None)
def pathcap(l,S=(),depth=3):
 if depth==0:return F(l+1,l-1)
 b=F(14*l,14*l-2)
 for k in (2,8):
  p=k*l-1
  if p not in S and prime(p):b=max(b,pathcap(p,S,depth-1))
 return F(l+1,l)*b

def D(S):
 return prod(F(q,q-1) for q in S)+prod(F(q,q+1 if q%3==2 else q-1) for q in S)/3-F(4,3)
@lru_cache(None)
def finite(S):
 ms=[1]
 for q in S:
  ns=[]
  for m in ms:
   while m<=B//2:ns.append(m);m*=q
  ms=ns
 used=F(0);cap=F(1)
 for m in ms:
  s=2*m
  while s<=B:
   if s>4 and s%3==2:
    used+=F(2,s)
    if s-1 not in S and prime(s-1):cap*=pathcap(s-1,S) if s-1<=4096 else F(s,s-2)
   s*=2
 return cap,F(1,3)+D(S)-used
# Least distinct primes >47 in each residue class.
small=[q for q in range(5,CUT+1) if prime(q)]
count=0;best=(F(0),None);fail=[]
for k in range(9):
 for S in combinations(small,k):
  for j in range(8-k+1):
   R=S+tuple([61,67,73,79,97,103,109,127][:j])+tuple([53,59,71,83,89,101,107,113][:8-k-j])
   if all(q%3==1 for q in R):continue
   cap,tail=finite(S);tail+=D(R)-D(S)
   a=20
   if tail>=1:fail.append((R,'tail'));continue
   value=cap/(1-tail)*(1+F(1,2**a))*prod(1+F(1,q*q) for q in R)
   count+=1
   if value>best[0]:best=(value,R)
   if value>=2:fail.append((R,float(value)))
assert count==20901 and not fail and best[0]<F(99,50)
print('support cases',count,'max < 99/50, representative',best[1])
P=F(1024,705)*pathcap(7)/F(4,3)*pathcap(31)/F(16,15)
assert P==F(1835008,1371507)
for a in range(2,20,2):
 assert (1+F(1,2**a))*prod(F(6*j+2,6*j+1) for j in range(1,a+2))<2
M=F(9,50);v=P/(1-F(4,3)*M/(1-M))*(1+F(1,2**20))/(1-M/5)
assert v<F(197,100)
print('3-free a>=20, reciprocal threshold 9/50, cap <197/100')
S=(5,); cap,tail=finite(S); full=cap/(1-tail)
assert full<F(151,100)
for absent,bound in [((7,),F(303,250)),((19,),F(11,8)),((7,19),F(138,125))]:
 assert full/prod(pathcap(l,S) for l in absent)<bound
path3=max(F(4,3),F(4,3)*F(24,22),F(4,3)*F(12,11)*max(pathcap(43,S),F(110,108)))
assert path3==F(112,75)
assert F(5,4)*F(4,3)*F(126,125)*F(8,7)<2
assert full/prod(pathcap(l,S) for l in (19,31))*path3*F(65,64)*F(126,125)<2
assert full/prod(pathcap(l,S) for l in (7,))*path3*F(65,64)*F(126,125)<2
assert F(7,5)/F(65,64)>F(11,8)
assert F(7,5)/(1+F(1,5**3))>F(11,8)
print('single repeated 5: source caps, 7 forced, 19 or 31 forced, ownership thresholds PASS')
