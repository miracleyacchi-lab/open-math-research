import numpy as np

def null(A,p):
 A=np.array(A,dtype=np.int64)%p;m,n=A.shape;k=0;P=[]
 for j in range(n):
  if k==m:break
  ids=np.flatnonzero(A[k:,j])
  if not len(ids):continue
  i=k+int(ids[0]);A[[i,k]]=A[[k,i]];A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
  col=A[:,j].copy();col[k]=0;A=(A-col[:,None]*A[k])%p;P.append(j);k+=1
 F=[j for j in range(n) if j not in P];Z=np.zeros((len(F),n),np.int64);Z[np.arange(len(F)),F]=1
 if P:Z[:,P]=-A[:k,F].T%p
 return Z

def pencils(B,C,p):
 q,n,U=B.shape;V=C.shape[-1];out=[]
 for h in range(n):
  i=(h-1)%n
  cols=[np.outer(B[j,k]-B[j,h],C[j,k]-C[j,h]).ravel() for j in range(q) for k in range(n) if k!=h]
  cols += [np.outer(B[k,i]-B[k,h],C[j,i]-C[j,h]).ravel() for j in range(q) for k in range(q) if j!=k]
  L=null(cols,p).reshape(-1,U,V);assert len(L)==2
  PB=np.hstack((-B[:,h].T,np.eye(U,dtype=np.int64)));PC=np.hstack((-C[:,h].T,np.eye(V,dtype=np.int64)))
  out.append(PB.T@L@PC%p)
 return np.array(out)

def run(u,v,q,p,rng):
 n=u+v-2;U=u-q;V=v-q;assert u*v==2*q*n+2
 B=rng.integers(0,p,(q,n,U));C=rng.integers(0,p,(q,n,V));L=pencils(B,C,p)
 # choose one hyperplane per pencil (target). Test actual base points in affine chart alpha_j=beta_j=1.
 coeff=rng.integers(0,p,(n,2));H=np.einsum('hk,hkij->hij',coeff,L)%p
 points=regular=quadratic=common_reduced=0; hist={}
 for j in range(q):
  for i in range(n):
   x=np.r_[np.eye(q,dtype=np.int64)[j],B[j,i]];y=np.r_[np.eye(q,dtype=np.int64)[j],C[j,i]]
   assert not np.any(np.einsum('i,hkij,j->hk',x,L,y)%p)
   fx=np.arange(u)!=j;fy=np.arange(v)!=j
   g=np.column_stack(((H@y)[:,fx],(x@H)[:,fy]))%p
   assert not np.any(g[i]);K=null(np.delete(g,i,axis=0),p)
   fullg=np.column_stack(((L@y)[:,:,fx].reshape(2*n,u-1),(x@L)[:,:,fy].reshape(2*n,v-1)))%p
   common_reduced+=len(null(fullg,p))==0
   points+=1;hist[len(K)]=hist.get(len(K),0)+1
   if len(K)==1:
    regular+=1;k=K[0];a=k[:u-1];b=k[u-1:];Q=int(a@H[i][np.ix_(fx,fy)]@b%p)
    quadratic+=Q!=0
 print('CASE',p,(u,v,n), 'q',q,'points',points,'common_reduced',common_reduced,'other_regular',regular,'quadratic_nonzero',quadratic,'tangent_nullities',hist,flush=True)
 return points,common_reduced,regular,quadratic

if __name__=='__main__':
 rng=np.random.default_rng(2026120613)
 for p in (1009,1013):
  totals=np.zeros(4,dtype=int)
  for u,v,q in [(3,4,1),(6,9,2),(5,14,2),(8,19,3),(7,32,3),(10,33,4),(13,18,4)]:
   totals+=run(u,v,q,p,rng)
  print('TOTAL',p,totals.tolist(),flush=True)
