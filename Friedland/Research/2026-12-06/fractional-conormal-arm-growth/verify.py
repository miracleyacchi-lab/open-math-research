import numpy as np
from itertools import product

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

def tangents(u,v,h):
 return np.eye(u*v,dtype=np.int64)[[i*v+j for i in range(u) for j in range(v) if i==h or j==h]]

def check(E,u,v,m,k,d,z,p):
 l=m+k;r=u*v-u-v+2-d
 assert len(E)==r and rank(E,p)==r
 Ks=[null(np.vstack([E,tangents(u,v,h)]),p) for h in range(l)]
 assert all(len(a)==d for a in Ks), (u,v,m,k,d,[len(a) for a in Ks])
 R=np.vstack([np.hstack([z[h,a]*Ks[h]@tangents(u,v,m+a).T%p for a in range(k)]) for h in range(m)])
 return rank(R,p)

def base(u,v,m,k,d,p):
 l=m+k;r=u*v-u-v+2-d
 rng=np.random.default_rng(1234+u*10000+v*100+m*10+k+d)
 X=np.eye(u,dtype=np.int64);Y=np.eye(v,dtype=np.int64)
 pairs=[(X[h],Y[h]) for h in range(l)]
 pairs += [(rng.integers(1,p,u),rng.integers(1,p,v)) for i in range(r-l)]
 z=np.array([[pow(h+1,a,p) for a in range(k)] for h in range(m)])
 E=np.array([np.outer(x,y).ravel()%p for x,y in pairs]);rr=check(E,u,v,m,k,d,z,p)
 return pairs,z,rr

def extend(u,v,ub,vb,m,k,db,blocks,p,eps=1):
 l=m+k;d=db+k*blocks
 pairs0,z,rr=base(ub,vb,m,k,db,p);assert rr==m*db
 X=np.eye(u,dtype=np.int64);Y=np.eye(v,dtype=np.int64)
 pairs=[];lim=[]
 def add(x,y,L=None):
  pairs.append((x%p,y%p));lim.append((np.outer(x,y) if L is None else L).ravel()%p)
 for x,y in pairs0:add(np.pad(x,(0,u-ub)),np.pad(y,(0,v-vb)))
 for i in range(u):
  for j in range(v):
   if i<ub and j<vb:continue
   if i<l or j<l:continue
   add(X[i],Y[j])
 arms=[('r',i) for i in range(ub,u)]+[('c',j) for j in range(vb,v)]
 assert len(arms)>=blocks*m
 # cyclic k-subsets of l: each coordinate appears k times among l anchors.
 V=np.array([[pow(j+1,i,p) for j in range(l)] for i in range(m)],dtype=np.int64)
 # C_{h,j}=small on selected coordinates; use perturbed C=delta on support, else 1+random variations.
 # Search deterministic scalar values, not random retries of rank certificates.
 rng=np.random.default_rng(6754+l)
 D=rng.integers(1,p,(l,l));support=np.array([[((j-h)%l)<k for j in range(l)] for h in range(l)])
 for eta in range(1,30):
  C=D.copy();C[support]=C[support]*eta%p
  if rank(C,p)<l:continue
  # H coordinates K_h=ker(V diag(C[h,:])); equations sum F_h in mark K. 
  KK=[null(V*C[h],p) for h in range(l)]
  R=np.vstack([np.hstack([z[h,a]*KK[h]@(V*C[m+a]).T%p for a in range(k)]) for h in range(m)])
  if rank(R,p)==m*k:break
 else:raise AssertionError('arm certificate')
 G=inv(C,p)
 for b in range(blocks):
  group=arms[b*m:(b+1)*m]
  for j in range(l):
   ga=G[j]@X[:l]%p;gb=G[j]@Y[:l]%p
   for w in null(V[:,j].reshape(1,-1),p):
    xe=np.zeros(u,dtype=np.int64);ye=np.zeros(v,dtype=np.int64)
    for (typ,i),c in zip(group,w):
     if typ=='r':xe[i]=c
     else:ye[i]=c
    add(xe+eps*ga,ye+eps*gb,np.outer(ga,ye)+np.outer(xe,gb))
 for typ,i in arms[blocks*m:]:
  for j in range(1,l):
   if typ=='r':add(X[i],Y[j]-Y[0])
   else:add(X[j]-X[0],Y[i])
 assert len(pairs)==u*v-u-v+2-d
 assert check(np.array(lim),u,v,m,k,d,z,p)==m*d
 rr=check(np.array([np.outer(x,y).ravel()%p for x,y in pairs]),u,v,m,k,d,z,p)
 assert rr==m*d
 return rr,eta

def literal(u,v,n,p):
 S=u+v-2;r=(n*u*v+n+S-1)//(n+S);t=r-n;d=u*v-r-S
 rng=np.random.default_rng(8800+u*10000+v*100+n)
 x=rng.integers(1,p,(r,u));y=rng.integers(1,p,(r,v));z=np.zeros((r,n),dtype=np.int64);z[:n]=np.eye(n,dtype=np.int64)
 # partition using 3:2 blocks plus singleton 1:1, assumes n<=1.5t
 k=n-t;assert k>=0 and 2*k<=t
 for b in range(k):
  z[n+2*b,3*b:3*b+3]=[1,1,1];z[n+2*b+1,3*b:3*b+3]=[1,2,3]
 for j in range(t-2*k):z[n+2*k+j,3*k+j]=1
 J=[]
 for i in range(r):
  J.append(np.kron(np.eye(n,dtype=np.int64),np.outer(x[i],y[i]).reshape(1,-1)))
  J.append(np.kron(z[i:i+1],np.kron(np.eye(u,dtype=np.int64),y[i:i+1])))
  J.append(np.kron(z[i:i+1],np.kron(x[i:i+1],np.eye(v,dtype=np.int64))))
 rr=rank(np.vstack(J),p);assert rr==n*u*v
 return r,t,d,rr

if __name__=='__main__':
 for p in (1009,1013):
  for u,v,m,k,d in [(5,5,3,2,5),(5,6,3,2,6),(6,5,3,2,6)]:
   _,_,rr=base(u,v,m,k,d,p);assert rr==m*d;print('BASE',p,u,v,m,k,d,rr,flush=True)
  for ub,vb,db in [(5,5,5),(5,6,6),(6,5,6)]:
   for blocks in (1,2):
    for a in (0,1,blocks*3):
     u=ub+a;v=vb+blocks*3-a
     print('EXTEND',p,u,v,db+2*blocks,extend(u,v,ub,vb,3,2,db,blocks,p),flush=True)
  for u,v,n in [(5,6,9),(5,8,13)]:
   S=u+v-2;r=(n*u*v+n+S-1)//(n+S);t=r-n;d=u*v-r-S
   if 0<t<n and 2*n<=3*t and 3*d<=2*S and d>0: print('LITERAL',p,u,v,n,literal(u,v,n,p),flush=True)
