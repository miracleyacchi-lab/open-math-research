from functools import lru_cache
ratios=((3,2),(4,3),(5,3),(5,2),(6,5),(7,4),(7,3))
@lru_cache(None)
def cost(blocks):
 # upper n <= (30-1)*(60-1), deficit <=1711
 dp=[0]+[10**9]*1711
 for j in range(1,len(dp)):
  dp[j]=min((dp[j-e]+k for e,k in blocks if j>=e),default=10**9)
 return dp
cnt=old=new=both=new_only=ratio32=0;examples=[];seen=set()
for u in range(5,31):
 for v in range(u,61):
  S=u+v-2
  for n in range(v,(u-1)*(v-1)+1):
   r=(u*v*n+n+S-1)//(n+S);t=r-n;d=u*v-r-S
   if not (0<t<n and 2<=d<=S-2):continue
   cnt+=1;E=n-t
   old_ok=(((n+t-1)//t+1<=u) and (((n+t-1)//t)*d<=S)) or E*d<=2*t
   integer=min(u-1,S//d)
   blocks=tuple(sorted(set([(m-1,1) for m in range(2,integer+1)]+[(m-k,k) for m,k in ratios if m+k<=u and m*d<=k*S])))
   new_ok=cost(blocks)[E]<=t
   old+=old_ok;new+=new_ok;both+=old_ok and new_ok;new_only+=new_ok and not old_ok
   ratio32+= (not old_ok and 2*n<=3*t and 3*d<=2*S)
   if new_ok and not old_ok:
    key=tuple((m,k) for m,k in ratios if m+k<=u and m*d<=k*S)
    if key not in seen:
     seen.add(key);examples.append((u,v,n,r,t,d,S,cost(blocks)[E],key))
print('range u5..30 v<=60 q1 2<=d<=S-2')
print('count',cnt,'old_two_conditions',old,'new_dp',new,'both',both,'new_not_old',new_only,'3:2_not_old',ratio32)
print('examples',examples[:12])
