#!/usr/bin/env python3
"""Exact GF(101) audit of the one-shared-mark residual Rado/Hall criterion.
For s=n-1, q=1, A0 has one-dimensional defect in each third slice block.
The one shared point has independent z coefficients per block, so each
residual matrix row may be chosen from an explicit n-dimensional subspace S_g.
Rado's condition dim sum(S_g,g in J)>=len(J) for every nonempty J
is equivalent to full-rank attainable residual. Finite verification only.
"""
import argparse,itertools,random,json,time
import numpy as np
from friedland_multi_residue_shared_marks_experiment import build
from friedland_multi_residue_rank_budget_audit import values

def rank_mod(mat,p=101):
 a=np.array(mat,dtype=np.int64,copy=True)%p
 if not a.size:return 0
 nr,nc=a.shape;r=0
 for j in range(nc):
  if r==nr:break
  candidates=np.flatnonzero(a[r:,j]);
  if not len(candidates):continue
  k=r+int(candidates[0]);a[[r,k]]=a[[k,r]]
  inv=pow(int(a[r,j]),-1,p)
  if inv!=1:a[r,j:]=a[r,j:]*inv%p
  nz=np.flatnonzero(a[r+1:,j]);
  if len(nz):
   ids=r+1+nz;cs=a[ids,j].copy()
   a[ids,j:]=(a[ids,j:]-cs[:,None]*a[r,j:])%p
  r+=1
 return r

def left_null_vector(M,p=101):
 # A=M.T; find a nonzero vector v with A*v=0, exactly one-dimensional kernel.
 A=np.array(M.T,dtype=np.int64,copy=True)%p
 if not A.size:raise AssertionError('empty matrix')
 nz=np.flatnonzero(np.any(A,axis=1));A=A[nz]
 nr,nc=A.shape;rank=0;pivot_cols=[]
 for j in range(nc):
  if rank==nr:break
  candidates=np.flatnonzero(A[rank:,j]);
  if not len(candidates):continue
  k=rank+int(candidates[0]);A[[rank,k]]=A[[k,rank]]
  inv=pow(int(A[rank,j]),-1,p)
  A[rank,j:]=A[rank,j:]*inv%p
  # full RREF above and below for reconstructing vector
  coeff=A[:,j].copy();coeff[rank]=0
  ids=np.flatnonzero(coeff)
  if len(ids):A[ids,j:]=(A[ids,j:]-coeff[ids,None]*A[rank,j:])%p
  pivot_cols.append(j);rank+=1
 assert rank==nc-1,(rank,nc)
 free=next(j for j in range(nc) if j not in set(pivot_cols))
 v=np.zeros(nc,dtype=np.int64);v[free]=1
 for i,col in enumerate(pivot_cols):v[col]=(-A[i,free])%p
 assert not np.any((M.T@v)%p)
 return v

def audit(n,t,p=101,seed=20261202):
 s=n-1;cfg=values(n,t,s);a,b,c=cfg['shape'];h=cfg['groups'];r=cfg['r'];q=cfg['shared_terms']
 assert q==1
 M=build(n,t,s,seed,shared=False,p=p)
 rng=random.Random(seed)
 xs=np.array([[rng.randrange(1,p) for _ in range(a)] for _ in range(r)],dtype=np.int64)
 ys=np.array([[rng.randrange(1,p) for _ in range(b)] for _ in range(r)],dtype=np.int64)
 x=xs[-1];y=ys[-1]
 subspaces=[];ranks=[]
 for g in range(h):
  indices=[(i*b+j)*c+g*n+k for i in range(a) for j in range(b) for k in range(n)]
  G=M[indices]
  H=left_null_vector(G,p).reshape(a,b,n)
  S=np.zeros((n,a+b),dtype=np.int64)
  for k in range(n):
   S[k,:a]=(H[:,:,k]@y)%p
   S[k,a:]=(x@H[:,:,k])%p
  ranks.append(rank_mod(S,p))
  subspaces.append(S)
 violations=[];min_margin=100000;min_dim=100000;by_size={}
 for mask in range(1,1<<h):
  selected=[g for g in range(h) if mask>>g&1]
  dim=rank_mod(np.vstack([subspaces[g] for g in selected]),p)
  margin=dim-len(selected)
  lohi=by_size.setdefault(len(selected),[100000,-1])
  lohi[0]=min(lohi[0],dim);lohi[1]=max(lohi[1],dim)
  min_margin=min(min_margin,margin);min_dim=min(min_dim,dim)
  if margin<0:violations.append({'subset':selected,'dim':dim})
 return {'n':n,'t':t,'s':s,'shape':cfg['shape'],'h':h,'p':p,'subspace_ranks':ranks,'all_subsets':(1<<h)-1,'min_rado_margin':min_margin,'violations':violations,'subset_sum_rank_range':by_size}

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--prime',type=int,default=101);args=p.parse_args()
 for n,t in [(3,1),(4,1),(5,1),(4,2)]:
  tic=time.perf_counter();out=audit(n,t,args.prime)
  out['seconds']=round(time.perf_counter()-tic,3)
  print(json.dumps(out),flush=True)
  assert not out['violations']
 print('ALL_ONE_SHARED_MARK_RADO_HALL_SUBSET_TESTS_PASSED',flush=True)
