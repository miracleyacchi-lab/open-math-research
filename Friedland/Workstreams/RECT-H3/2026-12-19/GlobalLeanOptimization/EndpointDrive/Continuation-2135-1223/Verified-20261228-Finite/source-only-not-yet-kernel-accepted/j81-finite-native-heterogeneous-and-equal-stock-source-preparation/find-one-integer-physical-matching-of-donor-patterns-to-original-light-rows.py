from pathlib import Path as P
from itertools import combinations
from collections import Counter,defaultdict
from math import ceil
import json,sys
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import csc_matrix
D=P(__file__).resolve().parent
def go(a,b,c,r,n,s):
 H,rem=divmod(r-c*n,s-n);N=c-H;assert rem==0 and min(H,N)>=2
 L=a+b-2;E=a*b-r;V=(s*L-E)//2;W=a-2*n;DUE=max(0,(E-n*L+1)//2);print('point',a,b,c,r,H,N,'budget:',DUE,V,W,flush=True)
 mask=(1<<(s-1))-1
 bits=lambda g:tuple(j for j in range(1,s) if g & (1<<(j-1)))
 maskval=lambda g:sum(bits(g))
 specs={}
 def part(rest,acc):
  if not rest:
   keys=tuple(sorted((maskval(g),max(bits(g))+1) for g in acc));specs.setdefault(keys,[[list(x),list(bits(g))] for x,g in sorted([((maskval(g),max(bits(g))+1),g) for g in acc])]);return
  i=rest&-rest;z=rest
  while z:
   if i&z:part(rest^z,acc+[z])
   z=(z-1)&rest
 for z in range(mask+1):
  if maskval(z)<=V:part(z,[])
 keys=list(specs);K=sorted(set(e for pat in keys for e in pat))
 pre=[]
 def lights(st,width,value,acc):
  if value>=DUE:
   pre.append(tuple(acc));return
  for k in range(st,len(K)):
   v,w=K[k];
   if w+width<=W:lights(k,width+w,value+v,acc+[K[k]])
 lights(0,0,0,[]); print('integer graph',len(K),len(keys),len(pre),flush=True)
 if not pre:return
 lkey=len(keys);arrays=np.zeros((len(K)+2,lkey+len(pre)))
 for j,pat in enumerate(keys+pre):
  side=1 if j<lkey else -1;arrays[0 if side==1 else 1,j]=1
  for p in pat:arrays[2+K.index(p),j]+=side
 lb=np.array([H,N]+[0]*len(K));ub=np.array([H,N]+[np.inf]*len(K))
 z=milp(np.array([0.000001*(len(p)+1)for p in keys]+[0.00001*len(p)for p in pre]),integrality=np.ones(lkey+len(pre)),bounds=Bounds(0,np.inf),constraints=[LinearConstraint(csc_matrix(arrays),lb,ub)],options=dict(time_limit=4,mip_rel_gap=.01))
 if z.x is None:print('not found',z.message,flush=True);return
 sol=np.rint(z.x).astype(int);assert (arrays@sol>=lb).all() and (arrays@sol<=ub).all()
 demand=defaultdict(list);bills=defaultdict(dict); h=0
 for k,(pat,x)in enumerate(zip(keys,sol[:lkey])):
  for _ in range(x):
   for typ,items in specs[pat]:demand[tuple(typ)].append((h,items))
   h+=1
 l=0
 for pat,x in zip(pre,sol[lkey:]):
  for _ in range(x):
   for typ in pat:
    h,items=demand[typ].pop();bills[h].setdefault(l,[]).extend(items)
   l+=1
 for h in range(H):
  gs=[j for ss in bills[h].values() for j in ss];assert len(set(gs))==len(gs) and set(gs)<=set(range(1,s)) and sum(gs)<=V
 for l in range(N):
  groups=[bills[h][l] for h in range(H) if l in bills[h]];assert sum(max(g)+1 for g in groups)<=W and sum(map(sum,groups))>=DUE
 point=dict(a=a,b=b,c=c,r=r,n=n,s=s,H=H,N=N,scope='native physical nonuniform optional grade matching; original strict volume yes, prior roster nonhit NOT asserted',V=V,W=W,DUE=DUE,edges=bills,donors=[(p,specs[p],int(x))for p,x in zip(keys,sol[:lkey])if x],light=[(p,int(x))for p,x in zip(pre,sol[lkey:])if x])
 (D/('physical-' +str(r)+'.json')).write_text(json.dumps(point,indent=2)+'\n');print('verified physically only',[(p,x)for p,_,x in point['donors']],point['light'],flush=True)
for x in [(17,19,39,173,4,5),(17,21,41,191,4,5),(20,23,46,244,4,6)]:go(*x)
