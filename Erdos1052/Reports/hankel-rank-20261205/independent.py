from fractions import Fraction as F
from math import isqrt,prod
import json
L=700000
spf=list(range(L+2))
for p in range(2,isqrt(L+1)+1):
 if spf[p]==p:
  for n in range(p*p,L+2,p):
   if spf[n]==n:spf[n]=p
primes=[p for p in range(3,L+1,2) if spf[p]==p and p!=5]
from bisect import bisect_right
from functools import lru_cache
@lru_cache(None)
def kids(p):
 n=p+1;out=[]
 while n>1:
  q=spf[n];n//=q
  if q not in (2,5):
   if q in out:return None
   out.append(q)
 return tuple(out)
def good(w):
 return all(w[i]*w[j+1]==w[i+1]*w[j] for i in range(len(w)-1) for j in range(i+1,len(w)-1))
def gap(T):
 stack=[((),{},F(1))];count=capmax=maxprime=0;delta=T-1
 while stack:
  P,parent,f=stack.pop();count+=1;delta=min(delta,(T-f)/2)
  cap=int(8*T/(T-f))+1;assert cap<=L
  capmax=max(capmax,cap);low=P[-1] if P else 2;maxprime=max(maxprime,low if P else 0)
  roots=set(P)-set(parent)
  for p in primes[bisect_right(primes,low):bisect_right(primes,cap)]:
   ch=kids(p)
   if ch is None or not set(ch)<=roots:continue
   g=f*F(p+1,p)
   if g>=T:continue
   Q=P+(p,);pa=parent|{q:p for q in ch}
   leaves=[q for q in Q if q not in pa.values()]
   if not good(leaves):continue
   ok=True
   for q in leaves:
    w=[]
    while q in pa:
     z=pa[q];w.append((z+1)//q);q=z
    if not good(w):ok=False;break
   if ok:stack.append((Q,pa,g))
 return [count,capmax,maxprime,str(delta)]
if __name__=='__main__':
 rows=json.load(open('verification.json'))['rows'];out={t:gap(F(t)) for t in rows};assert out==rows
 print(json.dumps({'rows':out,'nodes':sum(r[0] for r in out.values()),'status':'MATCH'},indent=2))
