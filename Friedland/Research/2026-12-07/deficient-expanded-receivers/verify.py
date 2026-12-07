import numpy as np
from math import gcd,lcm
from scan import params,grid,cd,allocation,local_cap

def rref(A,p,full=True):
 A=np.array(A,dtype=np.int64,copy=True)%p; m,n=A.shape;k=0; piv=[]
 for j in range(n):
  if k==m:break
  nz=np.flatnonzero(A[k:,j])
  if not len(nz):continue
  i=k+nz[0];A[[i,k]]=A[[k,i]]
  A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
  start=0 if full else k+1;col=A[start:,j].copy()
  if full:col[k]=0
  A[start:,j:]=(A[start:,j:]-col[:,None]*A[k,j:])%p
  piv.append(j);k+=1
 return A,piv

def null(A,p):
 A=np.asarray(A,dtype=np.int64);R,J=rref(A,p);n=A.shape[1];K=[i for i in range(n) if i not in J]
 X=np.zeros((n,len(K)),dtype=np.int64);X[K,np.arange(len(K))]=1
 X[J,:]=-R[:len(J),K]%p
 assert not np.any(A@X%p)
 return X

def rank(A,p):return len(rref(A,p,False)[1])

def graph_full_coordinate(a,b,d,F,W,p,seed):
 S,D,r,L,e,u,h,B=params(a,b,d);assert L==2 and d+u==b-1 and 3*F+2*W<=b
 rng=np.random.default_rng(seed);t=b-1;A0=D-2*b;Ht=h+3*u
 assert A0>=0 and Ht==b-3-A0
 # Actual enlarged graph coordinates from prior multiple-cut proof: R_j,Q_j and free rows.
 T=[]; nodes=np.arange(1,b+1,dtype=np.int64)
 for i in range(3*F+2*W):
  cols=[j for j in range(b) if j!=i];mat=np.zeros((D,t),dtype=np.int64)
  mat[cols,np.arange(t)]=1
  mat[b+np.array(cols),np.arange(t)]=-(nodes[i]+nodes[cols])%p
  mat[2*b:,:]=rng.integers(p,size=(A0,t),dtype=np.int64)
  T.append(mat)
 K=[A@null(rng.integers(p,size=(u,t),dtype=np.int64),p)%p for A in T]
 assert all(A.shape[1]==d for A in K)
 E=[];R=[]
 for s in range(F):
  ids=list(range(3*s,3*s+3));ext=null(np.concatenate([T[i] for i in ids],axis=1),p);assert ext.shape[1]==Ht
  E.append(T[ids[0]]@ext[:t]%p)
  U=null(np.concatenate([K[i] for i in ids],axis=1),p);assert U.shape[1]==h
  R.append(K[ids[0]]@U[:d]%p)
 lam=[]
 for j in range(W):
  ids=[3*F+2*j,3*F+2*j+1];P=np.concatenate([K[i] for i in ids],axis=1)
  q=null(P.T,p).T;assert q.shape==(e,D);lam.append(q)
 for X in E:
  for j in range(1,W+1):
   assert rank(np.concatenate([Y@X%p for Y in lam[:j]],axis=0),p)==min(Ht,j*e)
 coeff=rng.integers(p,size=(W,F),dtype=np.int64)
 J=np.concatenate([np.concatenate([int(coeff[j,s])*(lam[j]@X%p)%p for s,X in enumerate(R)],axis=1) for j in range(W)],axis=0)
 rr=rank(J,p);bound=min(F*h,allocation(F,W,Ht,e));assert rr>=bound
 return rr,bound,F*W

def actual(a,b,c,d,p,seed):
 S,D,r,L,e,u,h,B=params(a,b,d);k=r-c;F=r-k*L;W=k-F
 assert cd(a*b*c,S+c)==r and F>0 and W*e>=F*h
 fc=d+u==b-1;old=grid(F,W,h,e,L,u,b,B,fc,0);new=grid(F,W,h,e,L,u,b,B,fc,2);Gd=lcm(gcd(r,a),gcd(r,b),gcd(r,c));assert old>=Gd>new
 rng=np.random.default_rng(seed)
 X=rng.integers(p,size=(r,a),dtype=np.int64);Y=rng.integers(p,size=(r,b),dtype=np.int64)
 H=null((X[:,:,None]*Y[:,None,:]).reshape(r,a*b),p);assert H.shape[1]==D
 H3=H.reshape(a,b,D);K=[]
 for i in range(r):
  A=np.concatenate([(H3*Y[i][None,:,None]).sum(axis=1),(H3*X[i][:,None,None]).sum(axis=0)],axis=0)%p
  K.append(null(A,p));assert K[-1].shape[1]==d
 src=[list(range(s*(L+1),(s+1)*(L+1))) for s in range(F)]
 start=F*(L+1);recv=[list(range(start+j*L,start+(j+1)*L)) for j in range(W)]
 assert start+W*L==r
 U=[];lam=[];G=np.zeros((k,r),dtype=np.int64)
 for s,ids in enumerate(src):
  G[s,ids]=1;R=null(np.concatenate([K[i] for i in ids],axis=1),p);assert R.shape[1]==h
  U.append(K[ids[0]]@R[:d]%p);assert rank(U[-1],p)==h
 for j,ids in enumerate(recv):
  G[F+j,ids]=1;A=null(np.concatenate([K[i] for i in ids],axis=1).T,p).T;assert A.shape==(e,D);lam.append(A)
 # Only the first component of each source is used for shared rows.
 alpha=rng.integers(p,size=(W,F),dtype=np.int64)
 for j in range(W):
  for s in range(F):G[F+j,src[s][0]]=alpha[j,s]
 J=np.concatenate([np.concatenate([int(alpha[j,s])*(lam[j]@U[s]%p)%p for s in range(F)],axis=1) for j in range(W)],axis=0)
 rr=rank(J,p);assert rr==F*h and rank(G,p)==k
 M=np.concatenate([(G[:,i,None,None]*A[None,:,:]).reshape(k*D,d)%p for i,A in enumerate(K)],axis=1)
 literal=rank(M,p);assert literal==r*d
 return (a,b,c,r), (L,e,u,h,F,W),old,new,Gd,rr,literal

def main():
 ng=na=0
 for p in (1009,1013):
  # Full coordinate controls, including positive A0 and varying cut codimension u.
  for a,b,d in [(4,12,10),(5,13,11),(5,18,15),(6,15,13),(7,18,15),(8,20,17),(9,24,21)]:
   z=params(a,b,d)
   if z is None or d+z[5]!=b-1:continue
   for F in range(1,min(3,b//3)+1):
    for W in range(1,min(4,(b-3*F)//2)+1):
     for attempt in range(5):
      try:
       out=graph_full_coordinate(a,b,d,F,W,p,811+p+100*a+10*F+W+attempt);break
      except AssertionError:
       print("GRAPH_RETRY",p,(a,b,d,F,W),attempt+1,flush=True)
       if attempt==4:raise
     ng+=1;print("GRAPH",p,(a,b,d,F,W),out,"attempt",attempt+1,flush=True)
  for i,(a,b,c,d) in enumerate([(4,12,14,10),(5,9,16,7),(5,13,22,11),(5,14,28,9),(5,19,38,12),(5,23,59,9),(6,10,23,8)]):
   for j in range(5):
    try:out=actual(a,b,c,d,p,10101+100*i+j);break
    except AssertionError:
     if j==4:raise
   na+=1;print('ACTUAL',p,out,'attempt',j+1,flush=True)
 print('ALL_CHECKS',ng,na,flush=True)
if __name__=='__main__':main()
