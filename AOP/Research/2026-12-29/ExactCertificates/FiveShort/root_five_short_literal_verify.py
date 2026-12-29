import numpy as np,json
from pathlib import Path
p=1009
def rr(A,full=True):
 A=np.array(A,dtype=np.int64)%p;r=0;pv=[]
 for j in range(A.shape[1]):
  nz=np.flatnonzero(A[r:,j])
  if not len(nz):continue
  k=r+int(nz[0]);A[[r,k]]=A[[k,r]]
  A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
  if full:
   z=A[:,j].copy();z[r]=0;A[:,j:]=(A[:,j:]-z[:,None]*A[r,j:])%p
  else:A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%p
  r+=1;pv.append(j)
  if r==len(A):break
 return A,pv
def kernel(A):
 R,pv=rr(A);out=[]
 for j in range(R.shape[1]):
  if j in pv:continue
  v=np.zeros(R.shape[1],dtype=np.int64);v[j]=1;v[pv]=-R[:len(pv),j]%p;out.append(v)
 return np.array(out,dtype=np.int64)
total=0
for f in sorted(Path('.').glob('AOP-Five-Axis-Short-G59-Literal-Factors-part*.json')):
 for x in json.load(open(f))['cases']:
  a,b,c,r=x['a'],x['b'],x['c'],x['r']
  X=np.asarray(x['originalX']);Y=np.asarray(x['originalY']);Z=np.asarray(x['originalZ'])
  assert X.shape==(r,a) and Y.shape==(r,b) and Z.shape==(r,c)
  assert all(np.any(v,axis=1).all() for v in (X,Y,Z)) and np.array_equal(Z[:c],np.eye(c,dtype=int))
  W=kernel([np.kron(X[i],Y[i]) for i in range(r)]);E=len(W);assert E==a*b-r==x['E']
  L=a+b-2;q=E-L;cols=[]
  for i in range(r):
   E0=np.array([np.kron(t,Y[i]) for t in np.eye(a,dtype=int)]+[np.kron(X[i],t) for t in np.eye(b,dtype=int)])@W.T
   R,pv=rr(E0);assert len(pv)==L;cols.append(R[:L])
  N=[kernel(C) for C in cols[:c]];assert all(A.shape==(q,E) for A in N)
  M=[]
  for j in range(c,r):
   M.append(np.concatenate([(cols[j]@N[i].T)*int(Z[j,i])%p for i in range(c)],axis=1))
  rank=len(rr(np.concatenate(M,axis=0),False)[1]);rank0=a*b*c-c*q+rank
  assert rank==x['reducedRank'] and rank0==min(a*b*c,r*(a+b+c-2))==x['originalRank']
  print('PASS literal',a,b,c,r,x['round'],'rank',rank0,'reduced',rank)
  total+=1
assert total==22
print('PASS all 22 literal cases (21 floor including perfect, 1 distinct ceiling)')
