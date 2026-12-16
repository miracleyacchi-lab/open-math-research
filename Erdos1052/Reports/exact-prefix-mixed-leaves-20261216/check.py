from fractions import Fraction as F
from array import array
from math import isqrt
from functools import lru_cache
S=10**12

def ceil(x): return -(-x.numerator//x.denominator)
def floor(x): return x.numerator//x.denominator
# log2 = 2 atanh(1/3), tail bounded by geometric series
l2=2*sum((F(1,(2*j+1)*3**(2*j+1)) for j in range(20)), F(0))
u2=l2+F(2,41*3**41)*F(9,8)
LO2=floor(S*l2); HI2=ceil(S*u2)
assert (LO2,HI2)==(693147180559,693147180560)

def logbounds(p):
 # odd truncation gives upper; even truncation gives lower
 u=sum((F((-1)**(j+1),j*p**j) for j in range(1,24)), F(0))
 return floor(S*(u-F(1,24*p**24))),ceil(S*u)

def run(T, mode):
 spf=array('I',range(T+2))
 for p in range(2,isqrt(T+1)+1):
  if spf[p]==p:
   for j in range(p*p,T+2,p):
    if spf[j]==j:spf[j]=p
 C={}
 for p in range(3,T+1,2):
  if spf[p]!=p or (mode=='h2' and p==5):continue
  v=p+1
  while v%2==0:v//=2
  if mode=='h2':
   while v%5==0:v//=5
  cs=[]
  while v>1:
   q=spf[v];cs.append(q);v//=q
  if mode=='h2' and p in (19,79):continue
  if len(cs)==len(set(cs)) and all(q in C for q in cs):C[p]=frozenset(cs)
 ps=list(C);leaves=[p for p in ps if not C[p]]
 if mode=='h2':
  B=F(5,2**60)+F(5,5**31)
  primes=[p for p in range(3,1001,2) if spf[p]==p]
  for h in range(1,61):
   for w in range(31):
    v=2**h*5**w
    if v>T+1 and all((v-1)%p for p in primes):B+=F(4,v)
  lower=LO2-ceil(S*(F(1,2**16)+F(1,5**8)))
 else:
  # All moving odd repeated bases have reciprocal sum <= 1/10000,
  # hence none <= T=10000. Pure large leaves + all mixed leaves.
  h=3
  while 2**h-1<=T:h+=2
  B=F(8,3*(2**h-2))+F(4,9999)
  lower=LO2-ceil(S*(F(1,2**11)+F(1,10**8)))
 upper=HI2
 tailbig=ceil(S*B)
 L={p:logbounds(p) for p in ps}
 @lru_cache(None)
 def tail(t):return tailbig+sum(ceil(F(2*S,p-1)) for p in leaves if p>t)
 def cap(t,roots):return sum(ceil(F(2*S,max(t,2*p-2))) for p in roots)+tail(t)
 count=0;surv=[]
 def rec(i,roots,low,high,sel):
  nonlocal count
  count+=1
  if low>upper:return
  if high+cap(T,roots)>=lower:surv.append(sel)
  for j in range(i,len(ps)):
   p=ps[j]
   # monotone in p; break safely for all later possible first vertex.
   if high+cap(p-1,roots)<lower:break
   cs=C[p]
   if cs<=roots:rec(j+1,(roots-cs)|{p},low+L[p][0],high+L[p][1],sel+(p,))
 rec(0,frozenset(),0,0,())
 print(mode,'T',T,'candidates',len(ps),'tail_scaled',tailbig,'lower_scaled',lower,'nodes',count,'survivors',len(surv))
 if mode=='h2':assert not surv
 else:
  assert surv
  for sel in surv:
   assert {3,5,7}<=set(sel)
   assert any(5 in C[p] and p in (19,79) for p in sel)
   assert 3 in C[5]
  print('pure prefix intersection',sorted(set.intersection(*(set(z) for z in surv))))
  print('suppliers of 5',sorted({p for z in surv for p in z if 5 in C[p]}))
 return surv
if __name__=='__main__':
 run(100000,'h2')
 run(10000,'moving')
 assert pow(2,9,19)==18 and pow(2,3,19)!=18 and pow(5,9,19)==1
 assert pow(2,39,79)==pow(5,39,79)==1
 print('source orders PASS')
 print('PASS')
