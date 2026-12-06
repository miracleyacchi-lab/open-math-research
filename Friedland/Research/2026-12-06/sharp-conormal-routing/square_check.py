# Standalone exact square witness and compressed relation-jet audit.
import numpy as np

def rref(a,p):
 a=np.array(a,dtype=np.int64).copy()%p; nr,nc=a.shape; k=0; piv=[]
 for j in range(nc):
  ix=np.flatnonzero(a[k:,j])
  if not len(ix):continue
  i=k+int(ix[0]);a[[k,i]]=a[[i,k]];a[k]=a[k]*pow(int(a[k,j]),-1,p)%p
  f=a[:,j].copy();f[k]=0;a=(a-f[:,None]*a[k])%p;piv.append(j);k+=1
  if k==nr:break
 return a,piv

def rank(a,p):return len(rref(a,p)[1])
def null(a,p):
 b,piv=rref(a,p);n=b.shape[1];free=[j for j in range(n) if j not in piv];z=np.zeros((len(free),n),dtype=np.int64)
 for i,j in enumerate(free):z[i,j]=1;z[i,piv]=-b[:len(piv),j]%p
 return z

def pairs(l,e):
 eye=np.eye(l,dtype=np.int64);out=[(eye[i],eye[i]) for i in range(l)]
 for j in range(l):
  b=(j+l-2)%l;c=(j+l-1)%l
  for s in range(1,l-2):
   k=(j+s)%l;y=np.zeros(l,dtype=np.int64);y[k]=b-c;y[b]=c-k;y[c]=k-b
   assert y.sum()==0 and y@np.arange(1,l+1)==0
   out.append((eye[j]+e*eye[k],y))
 return out

def relation(l,e,p):
 cols=[]
 for j in range(l):
  for k in range(l):
   if j==k:continue
   ids=[i for i in range(l) if i!=j and i!=k]
   for i in ids[:-1]:cols.append((i,ids[-1],j,k))
 ps=pairs(l,e)[l:];A=np.zeros((len(ps)*(l-1),len(cols)),dtype=np.int64)
 for z,(x,y) in enumerate(ps):
  for q,(i,b,j,k) in enumerate(cols):
   v=x[j]*y[k]
   if i<l-1:A[z*(l-1)+i,q]+=v
   if b<l-1:A[z*(l-1)+b,q]-=v
 return A%p

for p in (1009,1013):
 for l in range(3,17):
  E=np.array([np.outer(x,y).ravel() for x,y in pairs(l,1)])
  assert rank(E,p)==l*(l-2)
  eye=np.eye(l*l,dtype=np.int64);Ks=[]
  for i in range(l):
   K=null(np.vstack([E,eye[[j*l+k for j in range(l) for k in range(l) if j==i or k==i]]]),p)
   assert len(K)==2;Ks.append(K)
  assert rank(np.vstack(Ks),p)==2*l
 print(p,'square witnesses at epsilon=1: 14/14')
 for l in range(4,9):
  A=relation(l,0,p);B=relation(l,1,p);K=null(A,p);L=null(A.T,p);m=l*(l-3)
  assert len(K)==len(L)==m and rank((L@(B-A)%p)@K.T,p)==m and rank(B,p)==len(B)
 print(p,'independent relation jet checks: 5/5')
