#!/usr/bin/env python3
"""Exact GF(101) tangent audit of n−s shared marks with full third-coordinate support.
Shows the block-local dimensional obstruction can be overcome in finite formats.
Does not prove the all-n,t,s generalization or any original Friedland problem.
"""
import argparse,random,time,json
import numpy as np
from friedland_marked_rectangular_residue_one_global import rank_exact
from friedland_multi_residue_rank_budget_audit import values

def build(n,t,s,seed,shared=True,p=101):
 cfg=values(n,t,s);a,b,c=cfg['shape'];r=cfg['r'];h=cfg['groups'];m=n+1;q=cfg['shared_terms']
 rng=random.Random(seed)
 xs=np.array([[rng.randrange(1,p) for _ in range(a)] for _ in range(r)],dtype=np.int32)
 ys=np.array([[rng.randrange(1,p) for _ in range(b)] for _ in range(r)],dtype=np.int32)
 zs=np.zeros((r,c),dtype=np.int32)
 for g in range(h):
  for k in range(m):
   t0=g*m+k
   if k<n:zs[t0,g*n+k]=1
   else:zs[t0,g*n:g*n+n]=1
 if shared:
  for idx in range(m*h,r):
   for z in range(c):zs[idx,z]=rng.randrange(1,p)
 assert r==m*h+q
 M=np.zeros((a*b*c,r*(a+b+c)),dtype=np.int64)
 for e in range(r):
  off=e*(a+b+c);x=xs[e];y=ys[e];z=zs[e]
  for k in np.flatnonzero(z):
   for j in range(b):M[(np.arange(a)*b+j)*c+k,off+np.arange(a)]=y[j]*z[k]%p
   for i in range(a):M[(i*b+np.arange(b))*c+k,off+a+np.arange(b)]=x[i]*z[k]%p
  for i in range(a):
   for j in range(b):M[(i*b+j)*c+np.arange(c),off+a+b+np.arange(c)]=x[i]*y[j]%p
 return M

def check(n,t,s,p=101,attempts=3):
 cfg=values(n,t,s);a,b,c=cfg['shape'];target=a*b*c
 results=[]
 for shared in (False,True):
  best=0;best_seed=None
  for attempt in range(attempts if shared else 1):
   seed=20261202+37*attempt
   M=build(n,t,s,seed,shared,p)
   rank=int(rank_exact(M,p))
   if rank>best:best=rank;best_seed=seed
   if rank==target:break
  results.append({'shared':shared,'rank':best,'seed':best_seed})
 return {'n':n,'t':t,'s':s,'shape':cfg['shape'],'r':cfg['r'],'rows':target,'local_deficit':cfg['local_deficit'],'tests':results,'shared_full':results[-1]['rank']==target}

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--max-n',type=int,default=5);p.add_argument('--max-t',type=int,default=2);p.add_argument('--p',type=int,default=101);args=p.parse_args()
 good=0
 for n in range(3,args.max_n+1):
  for t in range(1,args.max_t+1):
   for s in range(2,n):
    start=time.perf_counter();r=check(n,t,s,args.p)
    r['elapsed']=round(time.perf_counter()-start,3)
    print(json.dumps(r),flush=True)
    assert r['shared_full'],r
    assert r['tests'][0]['rank']<r['rows'],r
    good+=1
 print('MULTI_RESIDUE_SHARED_MARKS_FINITE_STRUCTURED_TESTS_PASSED',good,flush=True)
