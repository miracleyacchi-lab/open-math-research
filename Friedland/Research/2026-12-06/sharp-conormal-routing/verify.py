import itertools as it
import numpy as np

def rref(a,p):
 a=np.array(a,dtype=np.int64).copy()%p; nr,nc=a.shape;k=0;piv=[]
 for j in range(nc):
  ix=np.flatnonzero(a[k:,j]);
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

def inv(a,p):
 n=len(a);b,piv=rref(np.hstack([a,np.eye(n,dtype=np.int64)]),p);assert piv==list(range(n));return b[:,n:]

def construct(u,v,l,d,p,eps):
 X=np.eye(u,dtype=np.int64);Y=np.eye(v,dtype=np.int64);pairs=[];lim=[]
 def add(x,y,z=None):
  pairs.append((x%p,y%p));lim.append((np.outer(x,y) if z is None else z).reshape(-1)%p)
 for i in range(l):add(X[i],Y[i])
 for i in range(l,u):
  for j in range(l,v):add(X[i],Y[j])
 d0=min(d,2)
 if d0==2:
  for x,y in square_pairs(l,square_epsilon(l,p))[l:]:add(x@X[:l],y@Y[:l])
 if l==3 and d0==1:add(X[:l].sum(0),Y[:l].sum(0))
 if l>=4 and d0==1:
  rect=[];rp=[]
  for a,b in it.combinations(range(l),2):
   for c,e in it.combinations(set(range(l))-{a,b},2):
    x=X[a]-X[b];y=Y[c]-Y[e];rect.append(np.outer(x,y).ravel());rp.append((x,y))
  _,piv=rref(np.array(rect).T,p);assert len(piv)==l*l-3*l+1
  for i in piv:add(*rp[i])
 a=[('c',j) for j in range(l,v)];b=[('r',i) for i in range(l,u)];arms=[]
 while a or b:
  if a:arms.append(a.pop(0))
  if b:arms.append(b.pop(0))
 C=np.array([[pow(j+1,i,p) for j in range(l)] for i in range(l)],dtype=np.int64);G=inv(C,p)
 for block in range(d-d0):
  group=arms[block*(l-1):(block+1)*(l-1)];assert len(group)==l-1
  for j in range(l):
   g=G[j];ga=g@X[:l]%p;gb=g@Y[:l]%p
   vv=np.array([[pow(j+1,i,p) for i in range(l-1)]],dtype=np.int64)
   for w in null(vv,p):
    xe=np.zeros(u,dtype=np.int64);ye=np.zeros(v,dtype=np.int64)
    for (typ,i),c in zip(group,w):
     if typ=='c':ye[i]=c
     else:xe[i]=c
    add((xe+eps*ga)%p,(ye+eps*gb)%p,np.outer(ga,ye)+np.outer(xe,gb))
 for typ,i in arms[(d-d0)*(l-1):]:
  for j in range(1,l):
   if typ=='c':add(X[j]-X[0],Y[i])
   else:add(X[i],Y[j]-Y[0])
 return pairs,np.array(lim)

def check(u,v,l,d,p):
 r=u*v-(u+v-2)-d
 def test(E):
  if rank(E,p)!=r:return False
  Ks=[]
  for h in range(l):
   idx=[i*v+j for i in range(u) for j in range(v) if i==h or j==h]
   k=null(np.vstack([E,np.eye(u*v,dtype=np.int64)[idx]]),p)
   if len(k)!=d:return False
   Ks.append(k)
  return rank(np.vstack(Ks),p)==l*d
 for eps in [1,2,3,4,5,7,11]:
  pairs,lim=construct(u,v,l,d,p,eps);assert len(pairs)==r
  assert test(lim),(u,v,l,d,p,'limit')
  if test(np.array([np.outer(x,y).ravel()%p for x,y in pairs])):return eps
 raise RuntimeError((u,v,l,d,p,'finite eps'))

def actual(u,v,n,p):
 S=u+v-2;r=(n*u*v+n+S-1)//(n+S);t=r-n;d=u*v-r-S;l=(n+t-1)//t+1
 assert 0<t<n and d>0 and l<=u and (l-1)*d<=S
 rng=np.random.default_rng(17+u*100+v*1000+n)
 x=rng.integers(1,p,size=(r,u));y=rng.integers(1,p,size=(r,v));E=np.array([np.outer(a,b).ravel()%p for a,b in zip(x,y)])
 Ks=[];Ts=[]
 for i in range(r):
  T=np.vstack([np.kron(np.eye(u,dtype=np.int64),y[i:i+1]),np.kron(x[i:i+1],np.eye(v,dtype=np.int64))])%p
  Ts.append(T);Ks.append(null(np.vstack([E,T]),p))
 assert rank(E,p)==r and all(len(K)==d for K in Ks)
 for a in range(t):
  group=list(range(a,n,t));A=np.vstack([Ks[h]@Ts[n+a].T%p for h in group]);assert rank(A,p)==len(group)*d
 z=np.zeros((r,n),dtype=np.int64);z[:n]=np.eye(n,dtype=np.int64)
 for h in range(n):z[n+h%t,h]=1
 J=[]
 for i in range(r):
  J.append(np.kron(np.eye(n,dtype=np.int64),np.outer(x[i],y[i]).reshape(1,-1)))
  J.append(np.kron(z[i:i+1],np.kron(np.eye(u,dtype=np.int64),y[i:i+1])))
  J.append(np.kron(z[i:i+1],np.kron(x[i:i+1],np.eye(v,dtype=np.int64))))
 assert rank(np.vstack(J),p)==n*u*v
 return r,d,l

# All square factors are integral. Each y is a sum-zero, weighted-sum-zero triple.
def square_pairs(l,eps):
 eye=np.eye(l,dtype=np.int64);pairs=[(eye[i],eye[i]) for i in range(l)]
 for j in range(l):
  b=(j+l-2)%l;c=(j+l-1)%l
  for s in range(1,l-2):
   k=(j+s)%l;y=np.zeros(l,dtype=np.int64)
   y[k]=b-c;y[b]=c-k;y[c]=k-b
   assert y.sum()==0 and y@np.arange(1,l+1)==0
   pairs.append((eye[j]+eps*eye[k],y))
 assert len(pairs)==l*(l-2)
 return pairs

def anchor_check(E,l,p):
 if rank(E,p)!=l*(l-2):return False
 eye=np.eye(l*l,dtype=np.int64);Ks=[]
 for i in range(l):
  K=null(np.vstack([E,eye[[j*l+k for j in range(l) for k in range(l) if j==i or k==i]]]),p)
  if len(K)!=2:return False
  Ks.append(K)
 return rank(np.vstack(Ks),p)==2*l

from functools import lru_cache
@lru_cache(None)
def square_epsilon(l,p):
 N=l*(l-1)*(l-3);m=l*(l-3)
 for e in range(1,min(p,N-m+2)):
  E=np.array([np.outer(x,y).ravel()%p for x,y in square_pairs(l,e)])
  if anchor_check(E,l,p):return e
 raise AssertionError((l,p))

def relation_matrix(l,eps,p):
 # independent relation-tuple calculation: F_i vanish on row/col i and diagonal,
 # and sum_i F_i=0. Eliminate one component per offdiagonal cell.
 cols=[]
 for j in range(l):
  for k in range(l):
   if j==k:continue
   inds=[i for i in range(l) if i!=j and i!=k]
   for i in inds[:-1]:cols.append((i,inds[-1],j,k))
 pairs=square_pairs(l,eps)[l:];A=np.zeros((len(pairs)*(l-1),len(cols)),dtype=np.int64)
 for z,(x,y) in enumerate(pairs):
  for c,(i,b,j,k) in enumerate(cols):
   val=x[j]*y[k]
   if i<l-1:A[z*(l-1)+i,c]+=val
   if b<l-1:A[z*(l-1)+b,c]-=val
 return A%p

if __name__=='__main__':
 for p in [1009,1013]:
  sq={l:square_epsilon(l,p) for l in range(3,17)}
  print('square',p,sq,flush=True)
  for l in range(4,9):
   A0=relation_matrix(l,0,p);A1=(relation_matrix(l,1,p)-A0)%p
   K=null(A0,p);L=null(A0.T,p);m=l*(l-3)
   assert len(K)==len(L)==m and rank((L@A1%p)@K.T,p)==m
   assert rank(relation_matrix(l,sq[l],p),p)==A0.shape[0]
   print('relation jet',p,l,'nullity',m,'jet rank',m,flush=True)
  count=0;maxeps=0
  for l in range(3,9):
   for u,v in [(l,l),(l,l+3),(l+1,l+1),(l+2,l+5)]:
    for d in range(1,(u+v-2)//(l-1)+1):
     e=check(u,v,l,d,p);count+=1;maxeps=max(maxeps,e)
  print('sharp rectangular limit and actual',p,count,'max eps',maxeps,flush=True)
  cases=[]
  for u in range(4,12):
   for v in range(u,15):
    for n in range(v,min(36,(u-1)*(v-1))+1):
     S=u+v-2;r=(n*u*v+n+S-1)//(n+S);t=r-n;d=u*v-r-S
     if not 0<t<n or d<=0:continue
     l=(n+t-1)//t+1
     if 4<=l<=u and (l-1)*d<=S<(l-1)*(d+1):cases.append((u,v,n,l,d))
  for u,v,n,l,d in sorted(cases,key=lambda c:c[0]*c[1]*c[2])[:4]:
   print('literal newly covered',p,(u,v,n),actual(u,v,n,p),flush=True)
