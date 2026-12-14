"""Exact modular regression for odd cross and mixed strip theorems."""
import numpy as np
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
def odd_cross(d,s,seed):
 assert d%2==1 and s>=(d+1)//2
 h=d//2;rng=np.random.default_rng(seed)
 nodes=[]
 for t in range(1,P):
  if all(pow(t*pow(v,-1,P)%P,k,P)!=1 for v in nodes for k in range(1,d)):nodes.append(t)
  if len(nodes)==2*s:break
 assert len(nodes)==2*s
 L=np.array([[[pow(nodes[2*q+j],i,P) for j in range(2)] for i in range(d)] for q in range(s)],dtype=np.int64)
 V0=np.zeros((s,s),dtype=np.int64);V1=np.zeros_like(V0)
 for j in range(s):
  for k in range(h):V0[j,(j+k)%s]=d+1 if k==0 else 1
  V1[j,(j+h)%s]=1
 z=rng.integers(1,P,(s,d),dtype=np.int64)
 def H(V):
  A=np.zeros((d*s,d*s),dtype=np.int64)
  for j in range(s):
   for q in range(s):
    u,w=L[q].T;K=(np.outer(u,w)-np.outer(w,u))%P
    A[j*d:(j+1)*d,q*d:(q+1)*d]=V[j,q]*K*z[j][None,:]%P
  return A
 H0,H1=H(V0),H(V1)
 ker,coker=null(H0),null(H0.T)
 assert len(ker)==len(coker)==s
 R=rank(coker@H1@ker.T%P);assert R==s,(d,s,R)
 for eps in range(1,20):
  V=(V0+eps*V1)%P
  if rank(V)==s and rank(H0+eps*H1)==d*s:break
 else:raise AssertionError('no epsilon')
 Y=inverse(V.T);bases=[]
 for i in range(d):
  for j in range(s):
   for x in null(np.stack((np.eye(d,dtype=np.int64)[i],z[j]))):bases.append((i,j,x))
 arms=[(x,Y[:,q]) for q in range(s) for x in null(L[q].T)]
 N=d*s*(d-2);assert len(bases)==N and len(arms)==s*(d-2)
 A=np.zeros((len(arms)*d,N),dtype=np.int64)
 for a,(x,y) in enumerate(arms):
  for c,(i,j,v) in enumerate(bases):A[a*d:(a+1)*d,c]=x[i]*y[j]*v%P
 R2=rank(A);assert R2==N,(d,s,R2,N)
 print(f'odd cross d={d}, s={s}: rank H0 {d*s-s}/{d*s}; induced {R}/{s}; eps={eps}; literal {R2}/{N}',flush=True)
def mixed(d,n,S,seed):
 assert n>=d and 1<=S<=d
 rng=np.random.default_rng(seed);k=S*n//d
 u=np.array([[pow(i+1,j,P) for j in range(S)] for i in range(k)],dtype=np.int64).reshape(k,S)
 z=np.array([[pow(i+1,j,P) for j in range(d)] for i in range(n)],dtype=np.int64)
 v=np.zeros((n,k),dtype=np.int64)
 for i in range(k):
  for ell in range(d):v[(i*d+ell)%n,i]=rng.integers(1,P)
 assert rank(v)==k
 V=v.copy()
 for e in np.eye(n,dtype=np.int64):
  if V.shape[1]==n:break
  W=np.column_stack([V,e])
  if rank(W)>V.shape[1]:V=W
 Y=inverse(V.T)
 arms=[]
 for i in range(n):
  xs=null(u[i].reshape(1,S)) if i<k else np.eye(S,dtype=np.int64)
  arms.extend((x,Y[:,i]) for x in xs)
 N=S*n*(d-1);assert len(arms)==S*n-k
 bases=[(i,j,x) for i in range(S) for j in range(n) for x in null(z[j].reshape(1,d))]
 A=np.zeros((len(arms)*d,N),dtype=np.int64)
 for a,(x,y) in enumerate(arms):
  for c,(i,j,v0) in enumerate(bases):A[a*d:(a+1)*d,c]=x[i]*y[j]*v0%P
 R=rank(A);assert R==N,(d,n,S,R,N)
 print(f'mixed d={d}, n={n}, S={S}: {len(arms)} arms, literal {R}/{N}',flush=True)
if __name__=='__main__':
 for d,s in [(3,2),(3,3),(5,3),(5,5),(5,6),(7,4),(7,7),(7,8),(9,9),(11,12)]:odd_cross(d,s,20261214+d+s)
 for d,n,S in [(3,3,1),(3,4,2),(4,7,3),(5,6,4),(5,9,5),(6,8,5),(7,11,6),(8,13,7),(9,10,9)]:mixed(d,n,S,20261214+d+n+S)
