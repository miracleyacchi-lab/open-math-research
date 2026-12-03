from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
import json,sys
B=int(sys.argv[1]) if len(sys.argv)>1 else 10000
sp=list(range(B+2))
for p in range(2,isqrt(B+1)+1):
 if sp[p]==p:
  for q in range(p*p,B+2,p):sp[q]=min(sp[q],p)
def fac(n):
 d={}
 while n>1:q=sp[n];d[q]=d.get(q,0)+1;n//=q
 return d

def solve(forbidden,W,require=(),exclude3=False):
 forbidden=set(forbidden);require=set(require)
 if exclude3:forbidden.add(3)
 cl={};leaves=[];opts=[]
 for p in range(3,B+1,2):
  if p in forbidden or p==5 or sp[p]!=p:continue
  f=fac(p+1);t=f.pop(5,0);f.pop(2)
  if t>W or any(k!=1 or q not in cl for q,k in f.items()):continue
  m=0;v=F(p+1,p);S={p}
  for q in f:
   a,b,z,Q=cl[q]
   if m&a:break
   m|=a;t+=b;v*=z;S|=Q
  else:
   if t>W:continue
   if not f:m=1<<len(leaves);leaves.append(p)
   cl[p]=(m,t,v,S);opts.append((m,t,v,S,p))
 bybit=[[x for x in opts if x[0]>>i&1] for i in range(len(leaves))]
 tails=[]
 for t in range(W+1):
  h=1 if t%2==0 else 2
  while (1<<h)*5**t<=B+1:h+=2
  tails.append(F(8,3*(1<<h)*5**t))
 tails=[sum(tails[:i+1]) for i in range(W+1)]
 K=F(B+2,B);target=F(5**W,2**((5**W).bit_length()-1));x=F(1,2**11);L=target/(1+x+x*x/2);H=target/(1-x)
 n=0;hits=[];mx=F(0);mn=None
 @lru_cache(None)
 def up(mask,budget):
  if not mask:return F(1)
  i=(mask&-mask).bit_length()-1;ans=up(mask^(1<<i),budget)
  for a,b,v,S,p in bybit[i]:
   if a&mask==a and b<=budget:ans=max(ans,v*K*up(mask^a,budget-b))
  return ans
 def dfs(mask,t,v,r,S,roots):
  nonlocal n,mx,mn
  n+=1
  if v>H:
   mn=v if mn is None else min(mn,v);return
  U=v*K**r*up(mask,W-t)/(1-tails[W-t])
  if U<L:
   mx=max(mx,U);return
  if mask:
   i=(mask&-mask).bit_length()-1
   dfs(mask^(1<<i),t,v,r,S,roots)
   for a,b,f,Q,p in bybit[i]:
    if a&mask==a and t+b<=W:dfs(mask^a,t+b,v*f,r+1,S|Q,roots+(p,))
   return
  if require<=S:hits.append(dict(roots=roots,t=t,F=str(v),U=str(v*K**r/(1-tails[W-t]))))
 dfs((1<<len(leaves))-1,0,F(1),0,set(),())
 return dict(forbidden=sorted(forbidden),require=sorted(require),W=W,B=B,leaves=leaves,vertices=len(cl),visited=n,dp_states=up.cache_info().currsize,hits=len(hits),examples=hits[:10],upper_reject=str(mx),lower_reject=str(mn) if mn is not None else None)

if __name__=='__main__':
 rows=[]
 for f in ([7,13],[79,157,313]):
  for W in (2,3):
   for no3 in (True,False):
    r=solve(f,W,exclude3=no3);rows.append(r);print({k:v for k,v in r.items() if k!='examples'},flush=True)
 open('gap23_'+str(B)+'.json','w').write(json.dumps(rows,indent=2))
