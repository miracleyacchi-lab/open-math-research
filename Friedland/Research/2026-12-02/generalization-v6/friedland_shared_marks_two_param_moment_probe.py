#!/usr/bin/env python3
"""Exact finite-field probe: all (x_t,y_t) on an explicit rational normal curve:
x_t[i]=lambda_t**i, y_t[j]=lambda_t**(a*j), so M_t entries are
lambda_t**(i+a*j), a true Vandermonde matrix of length ab.
This provides a potential symbolic route but NOT a proof for all n,t,s.
"""
import argparse,random,json,time
import numpy as np
from friedland_multi_residue_rank_budget_audit import values
from friedland_marked_rectangular_residue_one_global import rank_exact

def build(n,t,s,p=101,shared=True,seed=20261202):
 d=values(n,t,s);a,b,c=d['shape'];r=d['r'];h=d['groups'];m=n+1
 assert r<p
 lam=list(range(1,r+1))
 rng2=random.Random(seed+1000)
 beta=[rng2.randrange(1,p) for _ in range(r)]
 xs=np.array([[pow(z,i,p) for i in range(a)] for z in lam],dtype=np.int64)
 ys=np.array([[pow(v,j,p) for j in range(b)] for v in beta],dtype=np.int64)
 zs=np.zeros((r,c),dtype=np.int64)
 for g in range(h):
  for i in range(m):
   if i<n:zs[g*m+i,g*n+i]=1
   else:zs[g*m+i,g*n:g*n+n]=1
 if shared:
  rng=random.Random(seed)
  for u in range(m*h,r):
   for k in range(c):zs[u,k]=rng.randrange(1,p)
 M=np.zeros((a*b*c,r*(a+b+c)),dtype=np.int64)
 for u in range(r):
  off=u*(a+b+c)
  x=xs[u];y=ys[u];z=zs[u]
  for k in np.flatnonzero(z):
   for j in range(b):M[(np.arange(a)*b+j)*c+k,off+np.arange(a)]=y[j]*z[k]%p
   for i in range(a):M[(i*b+np.arange(b))*c+k,off+a+np.arange(b)]=x[i]*z[k]%p
  for i in range(a):
   for j in range(b):M[(i*b+j)*c+np.arange(c),off+a+b+np.arange(c)]=x[i]*y[j]%p
 return M

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--max-n',type=int,default=5);p.add_argument('--max-t',type=int,default=2);p.add_argument('--p',type=int,default=101);args=p.parse_args()
 for n in range(3,args.max_n+1):
  for t in range(1,args.max_t+1):
   for s in range(2,n):
    d=values(n,t,s)
    if d['r']>=args.p:continue
    start=time.perf_counter();out=[]
    for shared in (False,True):
     M=build(n,t,s,p=args.p,shared=shared)
     out.append(int(rank_exact(M,args.p)))
    result={'n':n,'t':t,'s':s,'shape':d['shape'],'r':d['r'],'old_rank':out[0],'new_rank':out[1],'need':M.shape[0],'full':out[1]==M.shape[0],'seconds':round(time.perf_counter()-start,2)}
    print(json.dumps(result),flush=True)
