"""Independent 3-free W=2,3 whole-forest envelopes. Exact, no size bound on true forest."""
from fractions import Fraction as F
from math import isqrt,prod
import json
from gap23 import solve
B=10000

def isprime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def factor(n):
 out=[]
 for d in range(2,isqrt(n)+1):
  while n%d==0:out.append(d);n//=d
  if d*d>n:break
 if n>1:out.append(n)
 return out

def verify(W):
 r=solve([],W,exclude3=True)
 assert r['hits']==0 and r['visited']==1
 cl={};L=set()
 for p in range(7,B+1,6):
  if not isprime(p):continue
  f=factor(p+1);t=f.count(5);ch=[v for v in f if v not in (2,5)]
  if len(ch)!=len(set(ch)) or any(q not in cl for q in ch):continue
  S={p};leaves=set()
  for q in ch:
   C,E,u=cl[q]
   if S&C:break
   S|=C;leaves|=E;t+=u
  else:
   if t>W:continue
   if not ch:leaves={p};L.add(p)
   cl[p]=(frozenset(S),frozenset(leaves),t)
 assert len(cl)==r['vertices'] and sorted(L)==r['leaves']
 # Independent iterative packing, exact leaf sets and charge counts.
 K=F(B+2,B); dp={(frozenset(),0):F(1)}
 for p,(S,E,t) in cl.items():
  z=K*prod(F(q+1,q) for q in S)
  for (A,w),v in list(dp.items()):
   if w+t<=W and not A&E:
    key=(A|E,w+t);dp[key]=max(dp.get(key,F(0)),v*z)
 # independent h-major tail, summing over t=0..W and h>=1
 tail=F(0)
 for t in range(W+1):
  for h in range(1,33):
   if (h+t)%2 and 2**h*5**t>B+1:tail+=F(2,2**h*5**t)
  h=33 if t%2==0 else 34
  tail+=F(2,2**h*5**t)*F(4,3)
 U=max(dp.values())/(1-tail)
 assert U==F(r['upper_reject'])
 T=F(5**W,2**((5**W).bit_length()-1));x=F(1,2048);lo=T/(1+x+x*x/2)
 assert U<lo
 return {'W':W,'vertices':len(cl),'leaves':sorted(L),'states_independent':len(dp),'states_primary':r['dp_states'],'U':str(U),'lower_required':str(lo),'tail':str(tail)}
print(json.dumps({'status':'THREE_FREE_SMALL_BUDGET_BOUNDS_VERIFIED','rows':[verify(2),verify(3)]},indent=2,sort_keys=True))
