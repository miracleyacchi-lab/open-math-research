from collections import Counter
from check import *
from math import ceil
cached=lru_cache(None)(dp_cost)
cnt=Counter();samples=Counter()
for a in range(4,100):
 for b in range(a,220):
  L=a+b-2
  for t in range(3,(a+1)//2):
   E=t*(L-t+1);R=a*b-E
   lo=max(b+1,(R-1)*L//(E+1)+1);hi=min((a-1)*(b-1)-1,R*L//E)
   for c in range(lo,hi+1):
    assert original(a,b,c)==(L,R,E)
    n=t*c-R
    if n<=0:continue
    if t==3 and n%2:
     u=n//2;v=c-u-1;H=L-3;m=(L-3)//2
     assert m<=v and u*H+m<=3*v+1
     assert H%2==0 or v-m+1>=u
     cnt["G5 nondivisible ternary"]+=1
     if cnt["G5 nondivisible ternary"]%30:continue
     cnt["G5 schedule samples"]+=1
     ts,ss=plan3(a,b,c)
     assert sum(ts)==R and len(ts)==c
     for i in range(u+1):
      e=0;loss=Counter(); A=a-ts[i];B=b-ts[i]
      for j,tj in enumerate(ts):
       ws=tuple(tj-1-w for w,tr in ss[j].items() if i in tr)
       if not ws:continue
       assert i!=j
       ej=sum(2*(tj-1-w) for w in ws);e+=ej
       # exact DP checked below; t<=3 values cached
       for r in range(2,min(4,A)+1):
        loss[r]+=tj+ej-cached(tj,r,ws)
      assert e>=E-ts[i]*L+ts[i]*(ts[i]-1)
      assert R-ts[i]>=A+B-1
      for r,l in loss.items():assert (A-r)*(B-r)>=l
    u=(n+t-2)//(t-1)
    if u*L>t*c:continue
    D=E-L
    if not D%2 or not u%2:continue
    assert u>=3 and u*D+1<=(c-u)*t*(t-1)
    cnt['G6 odd rounded occupancy']+=1
    key=t,u
    if samples[key]<5:
     ss,nb,nm=plan(t,L,u,c-u)
     samples[key]+=1
     cnt['G6 sampled moved']+=int(nm>0)
print('exact arithmetic',dict(cnt),'G6 schedule samples',sum(samples.values()),flush=True)
