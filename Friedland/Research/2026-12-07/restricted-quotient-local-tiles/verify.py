import numpy as np
from math import lcm,gcd
from scan import params,cd,old_prefix,grid
from local_tile import local_grid

def rank_basis(A,p,full=True):
 A=np.array(A,dtype=np.int64,copy=True)%p;m,n=A.shape;J=[];k=0
 for j in range(n):
  if k==m:break
  nz=np.flatnonzero(A[k:,j])
  if not len(nz):continue
  i=k+int(nz[0]);A[[k,i]]=A[[i,k]]
  A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
  s=0 if full else k+1;col=A[s:,j].copy()
  if full:col[k]=0
  A[s:,j:]=(A[s:,j:]-col[:,None]*A[k,j:])%p
  J.append(j);k+=1
 return A,J

def rank(A,p):return len(rank_basis(A,p,False)[1])
def null(A,p):
 R,J=rank_basis(A,p);n=R.shape[1];K=[i for i in range(n) if i not in J]
 X=np.zeros((n,len(K)),dtype=np.int64);X[K,np.arange(len(K))]=1;X[J,:]=-R[:len(J),K]%p
 assert not np.any(A@X%p)
 return X

def normals(a,b,d,p,rng):
 S,D,r,L,e,u,qmax,B=params(a,b,d)
 X=rng.integers(p,size=(r,a),dtype=np.int64);Y=rng.integers(p,size=(r,b),dtype=np.int64)
 H=null((X[:,:,None]*Y[:,None,:]).reshape(r,a*b),p);assert H.shape[1]==D
 H=H.reshape(a,b,D);K=[]
 for i in range(r):
  M=np.concatenate([(H*Y[i][None,:,None]).sum(axis=1),(H*X[i][:,None,None]).sum(axis=0)],axis=0)%p
  N=null(M,p);assert N.shape[1]==d;K.append(N)
 return K

def groups(K,d,L,e,qs,W,p):
 F=len(qs);src=[list(range(s*(L+1),(s+1)*(L+1))) for s in range(F)]
 st=F*(L+1);recv=[list(range(st+i*L,st+(i+1)*L)) for i in range(sum(qs)+W)]
 end=st+len(recv)*L;assert end<=len(K)
 lambdas=[null(np.concatenate([K[i] for i in ids],axis=1).T,p).T for ids in recv]
 assert all(x.shape==(e,K[0].shape[0]) for x in lambdas)
 pos=0;R=[];h=[]
 G=np.zeros((F+len(recv),end),dtype=np.int64)
 for s,ids in enumerate(src):G[s,ids]=1
 for j,ids in enumerate(recv):G[F+j,ids]=1
 for s,ids in enumerate(src):
  U=null(np.concatenate([K[i] for i in ids],axis=1),p);assert U.shape[1]==d-e
  # The first component is injective precisely when the other L normal spaces are direct.
  assert all(rank(np.concatenate([K[i] for i in ids if i!=omit],axis=1),p)==L*d for omit in ids)
  A=[K[i]@U[j*d:(j+1)*d]%p for j,i in enumerate(ids)]
  Q=qs[s];E=[]
  for i in range(Q):
   G[F+pos+i,ids[0]]=1;E.append(lambdas[pos+i]@A[0]%p)
  Z=null(np.concatenate(E,axis=0),p) if E else np.eye(d-e,dtype=np.int64)
  h.append(d-e-Q*e);assert Z.shape[1]==h[-1];R.append([x@Z%p for x in A]);pos+=Q
 return src,lambdas[pos:],R,h,G,end

def first_matrix(R,h,lam,inds,rows,p,rng):
 widths=[h[i] for i in inds];A=np.zeros((len(rows)*lam[0].shape[0],sum(widths)),dtype=np.int64);e=lam[0].shape[0]
 for k,j in enumerate(rows):
  off=0
  for i in inds:
   A[k*e:(k+1)*e,off:off+h[i]]=int(rng.integers(1,p))*(lam[j]@R[i][0]%p)%p;off+=h[i]
 return A

CASES=[(5,23,57,10),(6,19,61,8),(6,24,78,10),(6,25,82,10),(6,26,84,11)]
def check_format(a,b,c,d,p,seed):
 rng=np.random.default_rng(seed);S,D,r,L,e,u,qmax,B=params(a,b,d);k=r-c;F=r-k*L;W=k-F;V=(b-L-1)//L;h=d-e;A=L+1
 assert L*u>=e and e>u and cd(a*b*c,S+c)==r
 Gdiv=lcm(gcd(r,a),gcd(r,b),gcd(r,c));old=old_prefix(F,W,h,e,V,B[:h]);full=grid(F,W,h,e,V,B[:h],0,0,False)[F,W];new=local_grid(F,W,h,e,V,B[:h],A,L,b)
 assert full>=Gdiv and new==0
 K=normals(a,b,d,p,rng);src,lam,R,hs,G,end=groups(K,d,L,e,[0]*F,W,p);assert end==r
 # Actual local tiles, using ONLY first source component in shared rows.
 tiles=0
 for i in range(1,F+1):
  for j in range(1,W+1):
   if A*i+L*j>b:continue
   M=first_matrix(R,hs,lam,list(range(i)),list(range(j)),p,rng)
   assert rank(M,p)==min(i*h,j*e),(a,b,i,j)
   tiles+=1
 # Full shared map uses actual independently chosen scalar coefficients.
 J=np.zeros((W*e,F*h),dtype=np.int64)
 for j in range(W):
  for s,ids in enumerate(src):
   coef=rng.integers(p,size=L+1,dtype=np.int64);G[F+j,ids]=coef
   J[j*e:(j+1)*e,s*h:(s+1)*h]=sum(int(x)*(lam[j]@v%p) for x,v in zip(coef,R[s]))%p
 jr=rank(J,p);assert jr==F*h and rank(G,p)==k
 M=np.concatenate([(G[:,i,None,None]*K[i][None,:,:]).reshape(k*D,d)%p for i in range(r)],axis=1)
 rr=rank(M,p);assert rr==r*d
 return (a,b,c,r), (L,e,u,h,F,W), (old,full,new),tiles,jr,rr

def check_mixed(p,seed):
 # Nonuniform local tile with e>u, Q=0 and Q=1. Overload and slack both checked.
 a,b,d=4,17,8;S,D,r,L,e,u,qmax,B=params(a,b,d);assert (L,e,u)==(3,3,1) and L*u>=e
 rng=np.random.default_rng(seed);K=normals(a,b,d,p,rng);src,lam,R,hs,G,end=groups(K,d,L,e,[0,1],2,p)
 assert end==17<=b and hs==[5,2]
 ranks=[]
 for inds,rows in [([0],[0]),([0,1],[0]),([0,1],[0,1]),([1],[0,1])]:
  M=first_matrix(R,hs,lam,inds,rows,p,rng);v=rank(M,p);assert v==min(sum(hs[i] for i in inds),e*len(rows));ranks.append(v)
 return (a,b,d,L,e,u),hs,ranks

if __name__=='__main__':
 tiles=full=0
 for p in (1009,1013):
  for i,case in enumerate(CASES):
   result=check_format(*case,p,27141+100*i+p);print('GF',p,result,flush=True);tiles+=result[3];full+=1
  print('GF',p,'mixed',check_mixed(p,83102+p),flush=True)
 print('VERIFIED all_r',full,'local_tiles',tiles,'mixed_profiles',8,flush=True)
