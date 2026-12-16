from fractions import Fraction as Q
from math import isqrt,prod
from functools import lru_cache
B=1048576
sp=list(range(B+2))
for p in range(2,isqrt(B+1)+1):
 if sp[p]==p:
  for j in range(p*p,B+2,p):
   if sp[j]==j:sp[j]=p
leaves=[];trees={};rmap={}
for z in range(7,B+1,6):
 if sp[z]!=z:continue
 n=z+1
 for p in (2,5):
  while n%p==0:n//=p
 mask=0;r=Q(z+1,z);good=True; nodes={z}
 while n>1:
  c=sp[n];n//=c
  if c not in trees:good=False;break
  bm,br,bn=trees[c]
  if bm&mask:good=False;break
  mask|=bm;r*=br;nodes|=bn
 if not good:continue
 if not mask:
  mask=1<<len(leaves);leaves.append(z)
 trees[z]=(mask,r,frozenset(nodes))
T=Q(B+1,B-1)
h=(B+1).bit_length();h+=1-h%2
u=Q(4,3*2**(h-1));w=Q(7,36);q=5
while 2*q<=B+1:
 s=2*q
 while s<=B+1:
  if s%3==2:w-=Q(2,s)
  s*=2
 q*=5
# Any path starting at a leaf >B has geometric abundance cap (1-2/(leaf+1))^-1.
# Any path crossing B has first new vertex >=B+1 so cap <=(B+2)/B < T.
# All possible leaves <=B are used in the relaxation, but not required to occur in real solution.
def cap(ban=()):
 by={};ban=set(ban)
 for z,(m,r,n) in trees.items():
  if n&ban:continue
  r*=T
  if m not in by or r>by[m]:by[m]=r
 one={m:r for m,r in by.items() if m.bit_count()==1}
 # singleton leaves not present in by can be omitted, no multis contain them.
 # All feasible forests can be extended in mask relaxation with missing singleton leaves.
 assert all(m&sum(one)==m for m in by)
 # Every multi closure is dominated by using the best single-leaf closures independently.
 dominated=all(r<=prod(x for bit,x in one.items() if bit&m) for m,r in by.items() if m.bit_count()>1)
 assert dominated,ban
 return Q(4,3)*prod(one.values())/(1-u-w)
base=cap();print('base',float(base),'trees',len(trees),'leaves',leaves,'tail',u+w)
A=12;E=11;threshold=Q(2)/(1+Q(1,2**A))/(1+Q(1,5**E))
forced=[]
for p in [7,13,19,31,37,61,73,79,103,127,157,199,313,397,499]:
 c=cap([p]);
 if c<threshold:forced.append(p);print('forced',p,float(c))
assert forced==[7,13,19,31,37,61,73,79,103,127,157,199,313,397,499]
print('forced',forced)
for ban,f in [([7,13],Q(16,13)),([79,157,313],Q(80,79)*Q(158,157)*Q(314,313))]:
 c=cap(ban)*f;print('fixed root',ban,float(c), 'a>=8,e>=41',float(c*(1+Q(1,2**8))*(1+Q(1,5**41))))

assert cap([7,13])*Q(16,13)*(1+Q(1,2**7))*(1+Q(1,5**6))<2
# General single repeated base, direct 3 root or 3 absent.
def prime(n):
 return n>1 and all(n%d for d in range(2,isqrt(n)+1))
@lru_cache(None)
def coarse(z,d=3):
 if not d:return Q(z+1,z-1)
 return Q(z+1,z)*max([Q(14*z,14*z-2)]+[coarse(k*z-1,d-1) for k in (2,8) if prime(k*z-1)])
P=Q(4,3)*coarse(7)*coarse(31)*coarse(127)*Q(3072,3071)
assert P==Q(52613349376,29841745383)
for q in (7,11,13):
 D=Q(q,q-1)+Q(q,3*(q-(1 if q%3==1 else -1)))-Q(4,3)
 if q==13:D-=Q(1,13) # candidate 25 composite
 C=P/(coarse(7) if q==7 else 1)/(1-D)*(1+Q(1,q*q))
 assert C*Q(33,32)<2
assert P/(1-Q(4,54))*(1+Q(1,17**2))*Q(33,32)<2
for a in (2,3,4):
 assert (1+Q(1,2**a))*Q(50,49)*Q(4,3)*prod(Q(p+1,p) for p in (7,13)[:a-2])<2
C3=Q(4,3)*max(Q(1),Q(24,22),Q(12,11)*max(coarse(43),Q(110,108)))
assert C3==Q(112,75)
P1=P*C3/Q(4,3)
assert P1/(1-Q(4,3*126))*(1+Q(1,127**2))*Q(1025,1024)<2
print('moving single repeat, small a, absence 5 caps PASS')
