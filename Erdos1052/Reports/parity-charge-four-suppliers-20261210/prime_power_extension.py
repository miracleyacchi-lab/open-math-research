from refined_charge import PS, leaf
from fractions import Fraction as F
from math import isqrt,prod
from functools import cache
rejected=0;pure_powers=[]
for w in range(16,24):
 for h in range(1+w%2,1+w%2+48,2):
  x=2**h*5**w-1
  for q in PS:
   if x%q==0 and x!=q:
    rejected+=1;y=x
    while y%q==0:y//=q
    if y==1:pure_powers.append((h,w,q))
    break
assert not pure_powers
z=F(15,8*(5**16-1));assert 2*5**15>100 and 3**100>2**100
assert leaf(16)[0]+F(5,6*(5**16-1))+F(2,2**100-1)<z
assert (2-F(1,2**35))*(1+F(1,5**41))/(1-z)<F(2**40,2**39+1)
B=2**19; sieve=bytearray(b'\1')*(B+1);sieve[:2]=b'\0\0'
for p in range(2,isqrt(B)+1):
 if sieve[p]:sieve[p*p::p]=b'\0'*((B-p*p)//p+1)
PR=tuple(p for p in range(2,B+1) if sieve[p])
@cache
def fact(x):
 n=x;F0=[]
 for p in PR:
  if p*p>n:break
  if n%p==0:
   e=0
   while n%p==0:n//=p;e+=1
   F0.append((p,e))
 if n>1:F0.append((n,1))
 assert x<=2**38+1 and prod(p**e for p,e in F0)==x
 return tuple(F0)
rows=[]
for a in range(1,39):
 f=dict(fact(2**a+1));c=f.pop(5,0);H=0;Q=list(f.items());P={};valid=True
 while Q:
  p,e=Q.pop();x=p**e
  if p in P or p in (2,5):valid=False;break
  P[p]=x;f=dict(fact(x+1));H+=f.pop(2,0)
  if f.pop(5,0):valid=False;break
  Q.extend(f.items())
 if valid and c:
  Y=(5**c).bit_length()-1
  if H+Y==a:rows.append((a,c,H,Y,sorted(P.items())))
assert [r[:4] for r in rows]==[(2,1,0,2),(6,1,4,2),(10,2,6,4)]
Q=2*5**16-1;A=1+F(1,5**41)
assert Q>2**38+1
assert F(4,3)*(1+F(1,Q))*A<F(8,5)
assert F(12,11)*F(14,13)*F(18,17)*(1+F(1,Q))*A<F(32,25)
print('PASS sole split 5; prime-power leaf rejections',rejected,'binary',rows,'factorizations',fact.cache_info().currsize)
