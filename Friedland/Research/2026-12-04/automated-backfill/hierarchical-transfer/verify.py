import numpy as np
import json
from planner import params,check

def rref(A,p):
 A=np.array(A,dtype=np.int64,copy=True)%p;n,m=A.shape;k=0;piv=[]
 for j in range(m):
  if k==n:break
  z=np.flatnonzero(A[k:,j])
  if not len(z):continue
  l=k+int(z[0]);A[[k,l]]=A[[l,k]];A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
  f=A[:,j].copy();f[k]=0;A[:,j:]=(A[:,j:]-f[:,None]*A[k,j:])%p;piv.append(j);k+=1
 return A,piv

def rank(A,p):return len(rref(A,p)[1])
def null(A,p):
 B,piv=rref(A,p);free=[j for j in range(B.shape[1]) if j not in piv];Q=np.zeros((B.shape[1],len(free)),dtype=np.int64)
 Q[free,np.arange(len(free))]=1;Q[piv,:]=-B[:len(piv),free]%p;return Q

def test(a,b,c,P,p,direct,trial=0):
 h,r,k,d=params(a,b,c);ns,edges,need=P;check(a,b,c,P)
 rng=np.random.default_rng(a*100000+b*1000+c+p+trial*10000000);X=rng.integers(1,p,(r,a),dtype=np.int64);Y=rng.integers(1,p,(r,b),dtype=np.int64)
 W=(X[:,:,None]*Y[:,None,:]%p).reshape(r,a*b);Q=null(W,p);K=a*b-r;assert Q.shape==(a*b,K)
 D=[];N=[]
 for x,y in zip(X,Y):
  E=np.vstack([np.kron(np.eye(a,dtype=np.int64),y),np.kron(x,np.eye(b,dtype=np.int64))])@Q%p;Z,piv=rref(E,p);assert len(piv)==h;D.append(Z[:h]);N.append(null(Z[:h],p))
 groups=[];off=0
 for i,n in enumerate(ns):groups.append(list(range(off,off+n))+[k+i]);off+=n
 incoming=[[] for _ in ns];G=np.zeros((k,c),dtype=np.int64);routes={(s,l):i for s,l,i in edges}
 for s,group in enumerate(groups):
  n=ns[s]
  for j,lab in enumerate(group[:-1]):
   G[lab,s]=1;l=n-j;dst=routes.get((s,l))
   if dst is not None:
    G[lab,dst]=pow(2,j+1,p)
    for other in group[j+1:]:
     incoming[dst].extend([np.kron(X[lab],Y[other])@Q%p,np.kron(X[other],Y[lab])@Q%p])
 # Check all the local limit conditions from actual rank-one factors.
 for i in range(c):
  prim=np.vstack([D[j]@N[k+i]%p for j in groups[i][:-1]]) if ns[i] else np.zeros((0,d),dtype=np.int64)
  assert rank(prim,p)==d-need[i]
  ext=np.array(incoming[i],dtype=np.int64).reshape((-1,K))@N[k+i]%p
  assert rank(np.vstack([prim,ext]),p)==d,('local',i,rank(np.vstack([prim,ext]),p),d)
 # Check a finite, genuine weighted matrix, independently of the limit.
 M=np.zeros((k*h,c*d),dtype=np.int64)
 for j in range(k):
  for i in np.flatnonzero(G[j]):M[j*h:(j+1)*h,i*d:(i+1)*d]=(D[j]@N[k+i]%p)*int(G[j,i])%p
 rr=rank(M,p);assert rr==c*d,(a,b,c,p,rr,c*d)
 print('GENUINE_WEIGHTED',a,b,c,p,'local',c,'rank',rr,'target',c*d,flush=True)
 if direct:
  Z=np.concatenate([-G.T,np.eye(c,dtype=np.int64)],axis=1).T%p;ia=np.eye(a,dtype=np.int64);ib=np.eye(b,dtype=np.int64);ic=np.eye(c,dtype=np.int64);rows=[]
  for x,y,z in zip(X,Y,Z):
   rows.extend(np.kron(np.kron(u,y),z)%p for u in ia);rows.extend(np.kron(np.kron(x,v),z)%p for v in ib);rows.extend(np.kron(np.kron(x,y),t)%p for t in ic)
  rr=rank(rows,p);assert rr==a*b*c
  print('DIRECT_TANGENT',a,b,c,p,rr,flush=True)
if __name__=='__main__':
 for key,P in json.load(open('plans.json')).items():
  a,b,c=map(int,key.split(','))
  for p in (1009,1013):
   for trial in range(8):
    try:
     test(a,b,c,P,p,a*b*c<=950,trial);break
    except AssertionError as e:
     print('REJECTED_TRIAL',a,b,c,p,trial,repr(e),flush=True)
   else:raise RuntimeError('all attempts failed')
