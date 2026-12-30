# Computational witness search only. MILP status/infeasibility is NOT used as proof.
import json, math, numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint, linprog
D='/tmp/h3-dot-fb-window/'
allcases=json.load(open(D+'PlanMILP-input.json'));out=[]
for v,jt in allcases:
 a,b,c,r,e=v;n=b-1;found=False;tries=0
 for j,t in jt:
  m=a-j-1
  for d in range(math.ceil((e+j+1)/b),min(a,e+j+1-n)+1):
   S=e+j+1-d
   if S<n or S>d*n:continue
   rows=[]
   for q in range(1,d+1):
    for p in range(min(q,j)+1):
     best=None
     for x in range(min(q-p,m)+1):
      u=min(m-x,a-d-p-x,a-1-p-x-max(0,j+1+x-q)*max(0,d-1))
      if u<0:continue
      score=u+d*x
      if best is None or (score,u)>(best[0],best[3]):best=(score,q,p,u,x)
     if best is not None:rows.append(best)
   if not rows:continue
   A=np.array([[1]*len(rows),[q for _,q,p,u,x in rows],[p for _,q,p,u,x in rows]],float);y=np.array([n,S,j*j],float);C=-np.array([z[0] for z in rows],float)
   lp=linprog(C,A_eq=A,b_eq=y,bounds=(0,n),method='highs')
   if not lp.success or -lp.fun+1e-7<m*d*j:continue
   tries+=1
   mi=milp(C,integrality=np.ones(len(rows)),bounds=Bounds(0,n),constraints=LinearConstraint(A,y,y),options={'time_limit':0.4,'mip_rel_gap':0})
   if mi.x is None:continue
   x=np.rint(mi.x).astype(np.int64)
   if (x<0).any() or not np.array_equal(np.rint(A@x).astype(np.int64),y.astype(np.int64)):continue
   rr=[list(z[1:]) for z,k in zip(rows,x) for _ in range(k)]
   if sum(u+d*vv for q,p,u,vv in rr)<m*d*j:continue
   out.append(dict(v=v,j=j,t=t,d=d,rows=rr));print('INTEGER-WITNESS',v,j,t,d,flush=True);found=True;break
  if found:break
 print('case',v,'candidate',found,'integer tries',tries,flush=True)
json.dump(out,open(D+'PlanMILP-raw.json','w'))
