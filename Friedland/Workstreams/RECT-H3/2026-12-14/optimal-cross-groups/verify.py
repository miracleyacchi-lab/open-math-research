"""Literal finite-field cross-block and full mixed-block regression, not the proof."""
import numpy as np
from itertools import combinations
P=1009

def rank(A,p=P):
 A=np.array(A,dtype=np.int64)%p;r=0
 for j in range(A.shape[1]):
  ii=np.flatnonzero(A[r:,j])
  if not len(ii):continue
  i=r+int(ii[0]);A[[r,i]]=A[[i,r]]
  A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
  A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%p
  r+=1
  if r==A.shape[0]:break
 return r

def null(A,p=P):
 A=np.array(A,dtype=np.int64)%p;rows,cols=A.shape;r=0;piv=[]
 for j in range(cols):
  ii=np.flatnonzero(A[r:,j])
  if not len(ii):continue
  i=r+int(ii[0]);A[[r,i]]=A[[i,r]]
  A[r]=A[r]*pow(int(A[r,j]),-1,p)%p
  for i in range(rows):
   if i!=r:A[i]=(A[i]-A[i,j]*A[r])%p
  piv.append(j);r+=1
  if r==rows:break
 out=[]
 for j in range(cols):
  if j in piv:continue
  x=np.zeros(cols,dtype=np.int64);x[j]=1
  for i,k in enumerate(piv):x[k]=-A[i,j]%p
  out.append(x)
 return np.array(out,dtype=np.int64).reshape(-1,cols)

def inverse(A,p=P):
 A=np.array(A,dtype=np.int64)%p;n=len(A)
 A=np.concatenate((A,np.eye(n,dtype=np.int64)),axis=1)
 for j in range(n):
  i=j+int(np.flatnonzero(A[j:,j])[0]);A[[i,j]]=A[[j,i]];A[j]=A[j]*pow(int(A[j,j]),-1,p)%p
  for i in range(n):
   if i!=j:A[i]=(A[i]-A[i,j]*A[j])%p
 return A[:,n:]

def cross(d,s,seed):
 assert d%2==0 and s>=d//2
 rng=np.random.default_rng(seed);z=rng.integers(1,P,(s,d),dtype=np.int64)
 # Every L_q is spanned by two columns of a Vandermonde matrix.
 # Pick distinct nodes avoiding repeated powers within any pair.
 nodes=[]
 for t in range(1,P):
  if all(pow(t*pow(v,-1,P)%P,k,P)!=1 for v in nodes for k in range(1,d)):
   nodes.append(t)
  if len(nodes)==2*s:break
 assert len(nodes)==2*s
 L=np.array([[[pow(nodes[2*q+j],i,P) for j in range(2)] for i in range(d)] for q in range(s)],dtype=np.int64)
 V=np.zeros((s,s),dtype=np.int64)
 for j in range(s):
  for k in range(d//2):V[j,(j+k)%s]=d+1 if k==0 else 1
 Y=inverse(V.T)
 # Full reduced conormal after the external arms and row constraints.
 H=np.zeros((d*s,d*s),dtype=np.int64)
 for j in range(s):
  for q in range(s):
   u,w=L[q].T
   K=(np.outer(u,w)-np.outer(w,u))%P
   H[j*d:(j+1)*d,q*d:(q+1)*d]=V[j,q]*K*z[j][None,:]%P
 R=rank(H);assert R==d*s,(d,s,R)
 # Independent literal tensor equations restricted to cell conormal bases.
 bases=[]
 for i in range(d):
  for j in range(s):
   for x in null(np.stack((np.eye(d,dtype=np.int64)[i],z[j]))):bases.append((i,j,x))
 arms=[(x,Y[:,q]) for q in range(s) for x in null(L[q].T)]
 N=d*s*(d-2);assert len(bases)==N and len(arms)==s*(d-2)
 A=np.zeros((len(arms)*d,N),dtype=np.int64)
 for h,(x,y) in enumerate(arms):
  for c,(i,j,v) in enumerate(bases):A[h*d:(h+1)*d,c]=x[i]*y[j]*v%P
 R2=rank(A);assert R2==N,(d,s,R2,N)
 print(f'cross d={d}, s={s}: reduced rank {R}/{d*s}, literal conormal rank {R2}/{N}',flush=True)

def local(a,b,d,n,seed):
 # Independent full local regression with actual shared factors, generic
 # diagonal marked points and arbitrary external rank-one arms.
 rng=np.random.default_rng(seed);z=rng.integers(1,P,(n,d),dtype=np.int64);bases=[]
 for i in range(a):
  for j in range(b):
   if i==j<n:continue
   constraints=[z[k] for k in (i,j) if k<n]
   ns=null(np.array(constraints,dtype=np.int64).reshape(-1,d))
   for v in ns:bases.append((i,j,v))
 N=d*a*b-n*(a+b+d-2);assert len(bases)==N
 t=(N+d-1)//d;x=rng.integers(1,P,(t,a),dtype=np.int64);y=rng.integers(1,P,(t,b),dtype=np.int64)
 A=np.zeros((t*d,N),dtype=np.int64)
 for col,(i,j,v) in enumerate(bases):A[:,col]=(x[:,i,None]*y[:,j,None]*v[None,:]%P).reshape(-1)
 R=rank(A);assert R==N,(a,b,d,n,R,N)
 print(f'local a={a}, b={b}, d={d}, n={n}, arms={t}: rank {R}/{N}',flush=True)

if __name__=='__main__':
 for d,s in [(4,2),(4,4),(4,5),(4,7),(6,6),(6,7),(8,9),(10,11)]:cross(d,s,20261214+d+s)
 for a,b,d,n in [(8,8,4,8),(9,9,4,9),(10,11,4,9),(13,13,4,13),(13,14,6,13)]:local(a,b,d,n,20261214+a+b)
