#!/usr/bin/env python3
"""Reconstruct the exact residual map for shared-mark tangent tests.
Column row-reduction of the old marked part, then independently rank the
small quotient map induced by x/y variations of the shared new points.
"""
import argparse,json
import numpy as np
from friedland_multi_residue_shared_marks_experiment import build
from friedland_multi_residue_rank_budget_audit import values

def row_rank_pivots(M,p):
 M=M.copy()%p;rows,cols=M.shape;r=0;pivots=[]
 for j in range(cols):
  if r==rows:break
  rr=np.flatnonzero(M[r:,j])
  if not len(rr):continue
  k=r+int(rr[0]);M[[r,k]]=M[[k,r]]
  inv=pow(int(M[r,j]),-1,p)
  if inv!=1:M[r,j:]=M[r,j:]*inv%p
  v=M[r+1:,j].copy();nz=np.flatnonzero(v)
  if len(nz):
   inds=r+1+nz
   M[inds,j:]=(M[inds,j:]-v[nz,None]*M[r,j:])%p
  pivots.append(j);r+=1
 return r,pivots,M

def check(n,t,s,p=101,seed=20261202):
 data=values(n,t,s);a,b,c=data['shape'];q=data['shared_terms'];h=data['groups'];r=data['r'];m=n+1
 old=build(n,t,s,seed,shared=False,p=p)
 new=build(n,t,s,seed,shared=True,p=p)
 base_cols=r*(a+b+c)
 shared_cols=[u*(a+b+c)+j for u in range(m*h,r) for j in range(a+b)]
 shared_set=set(shared_cols)
 other_cols=[j for j in range(base_cols) if j not in shared_set]
 assert np.all(old[:,shared_cols]==0)
 assert np.array_equal(old[:,other_cols],new[:,other_cols])
 Z=np.hstack([old[:,other_cols],new[:,shared_cols]]).astype(np.int64)
 rankA,pivA,Z=row_rank_pivots(Z[:,:],p) if False else (None,None,Z)
 # Restrict elimination to the base part, but perform all corresponding row operations
 # on the appended extra columns as well.
 N=Z.shape[0];nbase=len(other_cols);rankA=0;pivA=[]
 for j in range(nbase):
  if rankA==N:break
  idx=np.flatnonzero(Z[rankA:,j])
  if not len(idx):continue
  k=rankA+int(idx[0]);Z[[rankA,k]]=Z[[k,rankA]]
  v=pow(int(Z[rankA,j]),-1,p)
  if v!=1:Z[rankA,j:]=Z[rankA,j:]*v%p
  vcol=Z[rankA+1:,j].copy();nz=np.flatnonzero(vcol)
  if len(nz):
   ids=rankA+1+nz
   Z[ids,j:]=(Z[ids,j:]-vcol[nz,None]*Z[rankA,j:])%p
  pivA.append(j);rankA+=1
 assert not np.any(Z[rankA:,:nbase]%p)
 residual=Z[rankA:,nbase:]
 rankR,pivR,echelon=row_rank_pivots(residual,p)
 assert rankA+rankR==N
 return {'p':p,'n':n,'t':t,'s':s,'original_rows':N,'base_rank':rankA,'quotient_rows':N-rankA,'expected_missing':h*q,'residual_shape':list(residual.shape),'residual_rank':rankR,'residual_pivots_original_columns':[shared_cols[z] for z in pivR]}

if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--p',type=int,default=101);args=ap.parse_args()
 for n,t,s in [(3,1,2),(4,1,2),(4,1,3),(5,1,2)]:
  print(json.dumps(check(n,t,s,args.p)),flush=True)
 print('EXACT_RESIDUAL_SCHUR_RANKS_VERIFIED',flush=True)
