import numpy as np
P=1009
rng=np.random.default_rng(786543)
def rank(A):
 A=A.copy()%P;r=0
 for j in range(A.shape[1]):
  xs=np.flatnonzero(A[r:,j])
  if len(xs)==0:continue
  k=r+xs[0];A[[r,k]]=A[[k,r]]
  A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,P)%P
  A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%P
  r+=1
  if r==len(A):break
 return r
def one(M,K,d):
 c=M*(d+1);l,r=divmod(c,K)
 if not r:return None
 ell=l+1
 t=rng.choice(np.arange(P), M,replace=False);v=rng.integers(P,size=M)
 DD=np.zeros((M,M),dtype=np.int64)
 for i in range(M):
  for j in range(M):
   if i!=j:DD[i,j]=int(v[j]-v[i])*pow(int(t[j]-t[i])%P,-1,P)%P
 W=rng.integers(P,size=(d,M));W[:,-1]=-W[:,:-1].sum(axis=1)%P
 Y=rng.integers(P,size=(M,K));Z=rng.integers(P,size=(M,ell))
 A=[]
 for i in range(M):
  V=np.vstack([Y[i],(W*DD[i])@Y%P])
  A.append((V[:,:,None]*Z[i][None,None,:]).reshape(d+1,-1))
 A=np.concatenate(A)%P
 D=W@Y%P
 extra=np.zeros((d,K,ell),dtype=np.int64);extra[:,:,-1]=D
 return rank(A),rank(np.concatenate([A,extra.reshape(d,-1)])),c,min(c+d,K*ell)
if __name__=='__main__':
 total=0;bad=[]
 for K in range(3,22):
  for d in range(1,K-1):
   for M in sorted(set([K+1,K+d,K+d+1,2*K-1,2*K])):
    if M<K+d:continue
    s=one(M,K,d)
    if s is None:continue
    total+=1
    if s[0]!=s[2] or s[1]!=s[3]:
     print('bad',M,K,d,s,flush=True);bad.append((M,K,d,s))
  print('K',K,'tested',total,'fail',len(bad),flush=True)
