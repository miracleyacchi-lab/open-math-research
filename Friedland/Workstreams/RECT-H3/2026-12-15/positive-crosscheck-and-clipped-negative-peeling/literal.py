import numpy as np
import json
from pathlib import Path
P=1009
a,b,c=7,23,27
R=(a*b*c+a+b+c-3)//(a+b+c-2)
assert R==80
# Deterministic literal integer factors, stored explicitly.
def owners(seed):
 rng=np.random.default_rng(seed)
 return [[rng.integers(P,size=j).tolist() for j in (a,b,c)] for _ in range(R)]
def rank_reduce(mat,p=P,full=False):
 A=np.array(mat,dtype=np.int64,copy=True)%p
 row=0;piv=[]
 for j in range(A.shape[1]):
  loc=np.flatnonzero(A[row:,j])
  if not len(loc):continue
  i=row+int(loc[0]);A[[row,i]]=A[[i,row]]
  A[row,j:]=A[row,j:]*pow(int(A[row,j]),-1,p)%p
  if row+1<len(A):A[row+1:,j:]=(A[row+1:,j:]-A[row+1:,j,None]*A[row,None,j:])%p
  piv.append(j);row+=1
  if row==len(A):break
 if full:
  for i,j in reversed(list(enumerate(piv))):
   A[:i,j:]=(A[:i,j:]-A[:i,j,None]*A[i,None,j:])%p
 return row,A,piv
def verify(O):
 rad=np.array([np.outer(x,y).ravel() for x,y,z in O])%P
 r,A,piv=rank_reduce(rad,full=True)
 assert r==R
 free=sorted(set(range(a*b))-set(piv))
 N=np.zeros((a*b,len(free)),dtype=np.int64);N[free,np.arange(len(free))]=1
 N[piv,:]=-A[:r,free]%P
 assert not (rad@N%P).any()
 E=len(free);N=N.reshape(a,b,E)
 rows=[]
 for x,y,z in O:
  left=np.einsum('j,ije->ie',y,N)%P
  right=np.einsum('i,ije->je',x,N)%P
  rows.extend(np.einsum('ie,k->iek',left,z).reshape(a,E*c)%P)
  rows.extend(np.einsum('je,k->jek',right,z).reshape(b,E*c)%P)
 r2,_,_=rank_reduce(rows)
 print('literal',a,b,c,'R',R,'radial rank',r,'quotient rank',r2,'needed',E*c,'total',r*c+r2,flush=True)
 return r2==E*c
if __name__=='__main__':
 fn=Path(__file__).with_name('literal.json')
 if fn.exists():assert verify(json.loads(fn.read_text())['owners'])
 else:
  for seed in range(20261215,20261218):
   O=owners(seed)
   if verify(O):
    fn.write_text(json.dumps(dict(prime=P,owners=O,shape=[a,b,c],R=R,seed=seed),separators=(',',':')))
    break
  else: raise AssertionError('no witness')
 print('PASS',flush=True)
