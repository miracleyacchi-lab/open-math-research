"""Exact cyclic-limit remainder audit. Python 3 + numpy + numba. No negative modular inference."""
import numpy as np
from numba import njit
@njit
def rank(A,p):
 A=A.copy()%p;m,n=A.shape;k=0
 inv=np.zeros(p,np.int64);inv[1]=1
 for z in range(2,p):inv[z]=p-(p//z)*inv[p%z]%p
 for j in range(n):
  if k==m:break
  i=k
  while i<m and A[i,j]==0:i+=1
  if i==m:continue
  for l in range(j,n):A[k,l],A[i,l]=A[i,l],A[k,l]
  for i in range(k+1,m):
   if A[i,j]:
    v=A[i,j]*inv[A[k,j]]%p
    for l in range(j,n):A[i,l]=(A[i,l]-v*A[k,l])%p
  k+=1
 return k

def null(A,p):
 A=A.copy()%p;m,n=A.shape;k=0;P=[]
 for j in range(n):
  if k==m:break
  ids=np.flatnonzero(A[k:,j]);
  if not len(ids):continue
  i=k+int(ids[0]);A[[i,k]]=A[[k,i]];A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
  col=A[:,j].copy();col[k]=0;A=(A-col[:,None]*A[k])%p;P.append(j);k+=1
 F=[j for j in range(n) if j not in P];Z=np.zeros((len(F),n),np.int64);Z[np.arange(len(F)),F]=1
 if P:Z[:,P]=-A[:k,F].T%p
 return Z

def check(n,u,v,q,t,p,rng):
 U,V=u-q,v-q;D=U*V
 B=rng.integers(0,p,(q,n,U));C=rng.integers(0,p,(q,n,V));Y=rng.integers(0,p,(t,U));Z=rng.integers(0,p,(t,V));X=rng.integers(0,p,(n,t))
 blocks=[];dims=[]
 for h in range(n):
  i=(h-1)%n
  cols=[np.outer(B[j,k]-B[j,h],C[j,k]-C[j,h]).ravel() for j in range(q) for k in range(n) if k!=h]
  cols += [np.outer(B[k,i]-B[k,h],C[j,i]-C[j,h]).ravel() for j in range(q) for k in range(q) if j!=k]
  cols += [np.outer(y,z).ravel() for y,z in zip(Y,Z)]
  W=np.array(cols,dtype=np.int64);K=null(W,p).reshape(-1,U,V);d=len(K);dims.append(d)
  if not d:
   blocks.append(np.zeros((0,t*(u+v)),np.int64));continue
  bb=[]
  for k in range(t):
   a=K@Z[k]%p;c=Y[k]@K%p
   bb.append(np.column_stack((a,c,a@B[:,h].T,c@C[:,h].T))%p)
  blocks.append(np.hstack(bb) if bb else np.zeros((d,0),np.int64))
 A=np.vstack(blocks);M=np.vstack([np.hstack([block[:,k*(u+v):(k+1)*(u+v)]*X[h,k]%p for k in range(t)]) if t else block for h,block in enumerate(blocks)])
 d0=max(0,D-min(q,U)*min(q,V)-q*(n-2)-t)
 assert min(dims)>=d0
 R=rank(M,p);single=rank(A[:,:u+v],p) if t else 0
 # rigorous lower bound from coordinate-local routing theorem: assigned t distinct h
 local=max(0,D-(U+V-1+min(q,U-1)*min(q,V-1)+q*(n-2)+t-1)) if t else d0
 assert local<=d0
 # one-hot specialization: each extra point supported at a distinct h
 X0=np.zeros_like(X);X0[np.arange(t),np.arange(t)]=1
 M0=np.vstack([np.hstack([block[:,k*(u+v):(k+1)*(u+v)]*X0[h,k] for k in range(t)]) if t else block for h,block in enumerate(blocks)])
 R0=rank(M0,p)
 if all(d==d0 for d in dims):
  assert R0<=t*(d0-local) # modular rank upper, not all generic by itself
 return d0,sum(dims),R,single,R0,local

def main():
 rng=np.random.default_rng(6120613)
 cases=[]
 for a in range(3,10):
  for b in range(a,13):
   for c in range(b,min(26,(a-1)*(b-1))+1):
    s=a+b+c-2;r=(a*b*c+s-1)//s;q,t=divmod(r,c);d=(a-q)*(b-q)-q*(c+q-2)-t
    if d>0 and t>0:cases.append((c,a,b,q,t))
 # reproducible stratified sample including all low-dimensional excluded controls
 by={}
 for case in cases:
  n,u,v,q,t=case;d=(u-q)*(v-q)-q*(n+q-2)-t
  by.setdefault((min(d,3),q),[]).append(case)
 chosen=[]
 for key,cc in sorted(by.items()):
  chosen += [cc[i] for i in np.linspace(0,len(cc)-1,min(12,len(cc)),dtype=int)]
 for case in [(3,3,3,1,1),(5,3,5,1,2),(7,3,7,1,3),(8,5,8,2,1),(11,5,10,2,1)]:
  if case not in chosen:chosen.append(case)
 total=full=lines=linesfull=bad=0
 for p in (1009,1013):
  for case in chosen:
   d,base,R,single,R0,local=check(*case,p,rng);n,u,v,q,t=case
   total+=1;full+=R==base;lines+=d==1;linesfull+=d==1 and R==base
   if d==1 and base==n and t*single>=n and R<n:bad+=1
   print('case',case,'p',p,'d',d,'actual_base',base,'extra_rank',R,'single',single,'onehot',R0,'local_defect',local,flush=True)
 print('SUMMARY',total,'full',full,'line',lines,'line_full',linesfull,'line sufficient but sampled failure',bad)
if __name__=='__main__':main()
