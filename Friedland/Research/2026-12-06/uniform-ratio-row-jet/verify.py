import numpy as np, networkx as nx
from numba import njit
@njit
def rr(A,p):
 A=A.copy()%p; piv=[]; i=0
 for j in range(A.shape[1]):
  k=i
  while k<A.shape[0] and A[k,j]==0:k+=1
  if k==A.shape[0]:continue
  tmp=A[i].copy();A[i]=A[k];A[k]=tmp
  a=A[i,j]; inv=1; e=p-2
  while e:
   if e%2:inv=inv*a%p
   a=a*a%p;e//=2
  A[i,j:]=A[i,j:]*inv%p
  for k in range(A.shape[0]):
   if k!=i and A[k,j]: A[k,j:]=(A[k,j:]-A[k,j]*A[i,j:])%p
  piv.append(j);i+=1
  if i==A.shape[0]:break
 return A,piv

def null(A,p):
 B,piv=rr(np.asarray(A,dtype=np.int64),p); free=[j for j in range(B.shape[1]) if j not in piv]; C=np.zeros((B.shape[1],len(free)),dtype=np.int64)
 for i,j in enumerate(free):
  C[j,i]=1
  for a,b in enumerate(piv):C[b,i]=-B[a,j]%p
 return C

def rank(A,p): return len(rr(np.asarray(A,dtype=np.int64),p)[1])

def certificate(m,k,u,v,d,p,rng):
 l=m+k;S=u+v-2;r=u*v-S-d
 if r<l:return False
 X=rng.integers(0,p,(r,u));Y=rng.integers(0,p,(r,v));X[:l]=np.eye(u,dtype=np.int64)[:l];Y[:l]=np.eye(v,dtype=np.int64)[:l]
 H=null(np.einsum('ri,rj->rij',X,Y).reshape(r,u*v),p)
 if H.shape[1]!=S+d:return False
 K=[];Q=[]
 for i in range(l):
  ix=list(range(i*v,(i+1)*v))+list(range(i,u*v,v)); A=H[ix,:]; K.append(null(A,p));Q.append(A)
 if any(B.shape[1]!=d for B in K):return False
 Z=rng.integers(0,p,(m,k)); M=np.vstack([np.hstack([Z[h,a]*(Q[m+a]@K[h])%p for h in range(m)]) for a in range(k)])
 return rank(M,p)==m*d

def flow(m,k,z,d):
 l=m+k;v=l+z;H=l+v-2+d;h=[H//l+int(i<H%l) for i in range(l)];r=[v-1-x for x in h];D=[(m-1)*x-(l-1) for x in h]
 G=nx.DiGraph(); G.add_node('s');G.add_node('t')
 for i in range(l):
  G.add_edge('s',('a',i),capacity=r[i]);G.add_edge(('b',i),'t',capacity=D[i])
  for j in range(l):
   if i!=j:G.add_edge(('a',i),('b',j),capacity=h[j]-1)
 value, f=nx.maximum_flow(G,'s','t'); assert value==sum(D),(m,k,z,d,h,value,sum(D));return h,r,D,[[f[('a',i)].get(('b',j),0) for j in range(l)] for i in range(l)]

def jet(m,k,z,d,p,rng):
 l=m+k;v=l+z;h,r,D,f=flow(m,k,z,d); gamma=np.vstack([np.eye(m,dtype=np.int64),rng.integers(0,p,(k,m))]);W=[];H=[];idx=[]
 for i in range(l):
  cols=[a for a in range(v) if a!=i];idx.append(cols);Y=rng.integers(0,p,(r[i],v-1));W.append(Y);H.append(null(Y,p))
  if H[-1].shape[1]!=h[i]:return False
 for j in range(l):
  B=null(gamma[j:j+1],p); g=gamma@B%p; rows=[]
  for a in range(l):
   if a!=j:rows.append(np.kron(g[a],H[j][idx[j].index(a)]))
  for i in range(l):
   if i==j:continue
   start=sum(f[i][:j]);
   for s in range(start,start+f[i][j]):
    y=np.zeros(v,dtype=np.int64);y[idx[i]]=W[i][s]; vv=y[idx[j]]@H[j]%p;rows.append(np.kron(g[i],vv))
  A=np.array(rows);assert A.shape==(h[j]*(m-1),h[j]*(m-1));
  if rank(A,p)!=A.shape[0]:return False
 return True

if __name__=='__main__':
 for p in [1009,1013]:
  rng=np.random.default_rng(61206+p); count=0
  # Small anchor counts, all square and pure rectangular finite bases.
  for l in range(3,11):
   for k in range(1,(l-1)//2+1):
    m=l-k
    for z in range(m):
     u=l;v=l+z;d=k*(u+v-2)//m
     assert any(certificate(m,k,u,v,d,p,rng) for _ in range(8)),(m,k,u,v,d,p)
     count+=1
  print('GF',p,'small pure bases',count,'PASS',flush=True)
  cases=[(7,2,0),(6,3,0),(7,4,0),(8,3,5),(10,1,9),(9,2,8),(8,3,7),(7,4,6),(6,5,5),(12,11,11),(20,3,19),(30,1,29),(25,24,24)]
  for m,k,z in cases:
   d=k*(2*(m+k)+z-2)//m
   assert any(jet(m,k,z,d,p,rng) for _ in range(8)),(m,k,z,d,p)
  print('GF',p,'row jet cases',len(cases),'PASS',flush=True)
 # Flow proof audit: bounded stress test, not basis of proof.
 c=0
 for l in range(11,31):
  for k in range(1,(l-1)//2+1):
   m=l-k
   for z in {0,1,m//2,m-1}:
    d=k*(2*l+z-2)//m;flow(m,k,z,d);c+=1
 print('bounded integral flow checks',c,'PASS',flush=True)
