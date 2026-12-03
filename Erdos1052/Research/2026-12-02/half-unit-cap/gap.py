from fractions import Fraction as F
from math import isqrt,prod
from collections import defaultdict
import json
B=10000;target=F(5,4)
sp=list(range(B+2))
for p in range(2,isqrt(B+1)+1):
 if sp[p]==p:
  for q in range(p*p,B+2,p):
   if sp[q]==q:sp[q]=p

def factor(n):
 d={}
 while n>1:
  q=sp[n];d[q]=d.get(q,0)+1;n//=q
 return d

def solve(forbidden,required=(),budget=1):
 forbidden=set(forbidden);required=set(required)
 cl={};leaves=[];opts=[]
 for p in range(7,B+1,6):
  if sp[p]!=p or p in forbidden:continue
  f=factor(p+1);t=f.pop(5,0);f.pop(2)
  if t>budget or any(k!=1 or q not in cl for q,k in f.items()):continue
  m=0;v=F(p+1,p);S={p}
  for q in f:
   a,b,z,Q=cl[q]
   if m&a:break
   m|=a;t+=b;v*=z;S|=Q
  else:
   if t>budget:continue
   if not f:m=1<<len(leaves);leaves.append(p)
   cl[p]=(m,t,v,S);opts.append((m,t,v,S,p))
 bybit=[[x for x in opts if x[0]>>i&1] for i in range(len(leaves))]
 tails=[]
 for t in range(2):
  h=1 if t==0 else 2
  while (1<<h)*5**t<=B+1:h+=2
  tails.append(F(8,3*(1<<h)*5**t))
 K=F(B+2,B);maxbelow=F(0);minabove=None;hits=0;n=0;maxroots=0;hitroots=[]
 def dfs(mask,t,v,r,S,roots):
  nonlocal maxbelow,minabove,hits,n,maxroots
  if mask:
   i=(mask&-mask).bit_length()-1
   dfs(mask^(1<<i),t,v,r,S,roots)
   for a,b,f,Q,p in bybit[i]:
    if a&mask==a and t+b<=budget:dfs(mask^a,t+b,v*f,r+1,S|Q,roots+(p,))
   return
  if not required<=S:return
  n+=1;maxroots=max(maxroots,r)
  if v>target:
   if minabove is None or v<minabove:minabove=v
  else:
   assert v!=target
   U=v*K**r/(1-tails[0]-(tails[1] if budget-t>=1 else 0))
   if U<target:maxbelow=max(maxbelow,U)
   else:
    hits+=1;hitroots.append(list(roots))
 dfs((1<<len(leaves))-1,0,F(1),0,set(),())
 return dict(forbidden=sorted(forbidden),required=sorted(required),budget=budget,B=B,leaves=leaves,vertices=len(cl),packings=n,maxroots=maxroots,maxbelow=str(maxbelow),minabove=str(minabove) if minabove else None,hits=hits,hitroots=hitroots)
if __name__=='__main__':
 rows=[solve([13,79,k]) for k in [7,19,31]]+[solve([79],required=[13]),solve([],budget=0),solve([13,79])]
 print(json.dumps(rows,indent=2))
