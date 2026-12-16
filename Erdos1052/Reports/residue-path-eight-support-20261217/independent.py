# Independent certificate: sieve + support masks, no smooth-number generation.
from fractions import Fraction as Q
from math import prod,isqrt
from functools import cache
B=65536; N=2100000
p=bytearray(b'\1')*(N+1);p[:2]=b'\0\0'
for i in range(2,isqrt(N)+1):
 if p[i]:p[i*i::i]=b'\0'*((N-i*i)//i+1)
small=[i for i in range(5,48) if p[i]]
large=[[i for i in range(48,150) if p[i] and i%3==r][:8] for r in (1,2)]
# Candidate s=2 mod3, even, with all odd factors in small support.
records=[]
for s in range(8,B+1,6):
 x=s;mask=0
 while x%2==0:x//=2
 for j,q in enumerate(small):
  if x%q==0:
   mask|=1<<j
   while x%q==0:x//=q
 if x==1:records.append((s,mask))
@cache
def upper(z,mask,depth):
 if depth==0:return Q(z+1,z-1)
 # if the next parent is beyond the two smallest admissible multipliers,
 # its full tail is bounded by 14*z/(14*z-2).
 v=[Q(1),Q(7*z,7*z-1)]
 for y in (2*z-1,8*z-1):
  if p[y] and not(y in small and mask>>small.index(y)&1):v.append(upper(y,mask,depth-1))
 return Q(z+1,z)*max(v)
def weight(S):
 plus=prod(Q(q,q-1) for q in S);minus=prod(Q(q,q-(1 if q%3==1 else -1)) for q in S)
 return plus+minus/3-1 # includes pure weights 1/3

def prefix(mask,exclude=()):
 c=Q(1);w=Q(0)
 for s,req in records:
  if req&~mask:continue
  w+=Q(2,s);z=s-1
  if not p[z] or z in exclude or (z in small and mask>>small.index(z)&1):continue
  c*=upper(z,mask,3) if z<=4096 else Q(z+1,z-1)
 return c,w
count=0;best=Q(0)
for mask in range(1<<len(small)):
 k=mask.bit_count()
 if k>8:continue
 S=[q for j,q in enumerate(small) if mask>>j&1];c,w=prefix(mask)
 for j in range(9-k):
  R=S+large[0][:j]+large[1][:8-k-j]
  if not any(q%3==2 for q in R):continue
  t=weight(R)-w;assert 0<=t<1
  v=c/(1-t)*Q(2**20+1,2**20)*prod(Q(q*q+1,q*q) for q in R)
  assert v<Q(99,50);best=max(best,v);count+=1
assert count==20901
for a in range(2,20,2):
 assert Q(2**a+1,2**a)*prod(1+Q(1,6*j+1) for j in range(1,a+2))<2
P=upper(7,0,3)*upper(31,0,3)/(1-Q(1,48));assert P==Q(1835008,1371507)
M=Q(9,50);assert P/(1-4*M/(3*(1-M)))*Q(2**20+1,2**20)/(1-M/5)<Q(197,100)
mask=1<<small.index(5)
def source(exclude):
 c,w=prefix(mask,exclude);return c/(1-(weight([5])-w))
assert source(())<Q(151,100) and source((7,))<Q(303,250) and source((19,))<Q(11,8) and source((7,19))<Q(138,125)
u=Q(4,3)*max(Q(1),Q(24,22),Q(12,11)*max(upper(43,mask,3),Q(110,108)));assert u==Q(112,75)
assert Q(5,4)*Q(4,3)*Q(126,125)*Q(8,7)<2
for absent in [(7,),(19,31)]:assert source(absent)*u*Q(65,64)*Q(126,125)<2
assert Q(7,5)/Q(65,64)>Q(11,8) and Q(7,5)/Q(126,125)>Q(11,8)
print('support cases',count,'max < 99/50; a>=20; reciprocal threshold 9/50; source caps and third leaf PASS')
