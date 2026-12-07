"""Finite differential controls for the unrepresented residual image.
All computations are exact modulo p. The tangent test is rank in Hom(K,C^4/BK).
"""
import numpy as np
from width_one import rank_mod

def rref(A,p):
 A=np.array(A,dtype=np.int64,copy=True)%p;m,n=A.shape;k=0;pv=[]
 for j in range(n):
  if k==m:break
  z=np.flatnonzero(A[k:,j])
  if not len(z):continue
  i=k+int(z[0]);A[[k,i]]=A[[i,k]];A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
  fac=A[:,j].copy();fac[k]=0;A[:,j:]=(A[:,j:]-fac[:,None]*A[k,j:])%p
  pv.append(j);k+=1
 return A,pv

def null(A,p):
 M,J=rref(A,p);n=M.shape[1];K=[i for i in range(n) if i not in J];N=np.zeros((n,len(K)),np.int64)
 N[K,np.arange(len(K))]=1;N[J,:]=-M[:len(J),K]%p;assert not np.any(A@N%p);return N

def invert(A,p):
 n=A.shape[0];M,J=rref(np.c_[A,np.eye(n,dtype=np.int64)],p);assert J==list(range(n));return M[:,n:]

def data(q,d,s,p,seed):
 rng=np.random.default_rng(seed);l=4+s;r=q*(4*d-s)//4
 I,J,K=np.array([(i,j,k) for i in range(q) for j in range(d+2) for k in range(d+2) if j<2 or k<2]).T
 Y=rng.integers(p,size=(l,d+2),dtype=np.int64);Z=rng.integers(p,size=(l,d+2),dtype=np.int64)
 Xo=rng.integers(p,size=(r,q),dtype=np.int64);Yo=rng.integers(p,size=(r,d),dtype=np.int64);Zo=rng.integers(p,size=(r,d),dtype=np.int64)
 x=rng.integers(p,size=q,dtype=np.int64);y=rng.integers(p,size=d,dtype=np.int64);z=rng.integers(p,size=d,dtype=np.int64)
 def four(x,y,z):
    yp=np.r_[0,0,y];zp=np.r_[0,0,z]
    return np.array([(J==j)*x[I]*zp[K] for j in range(2)]+[(K==k)*x[I]*yp[J] for k in range(2)])%p
 extra=np.array([(I==i)*y0[J]*z0[K] for y0,z0 in zip(Y,Z) for i in range(q)])%p
 A=np.concatenate([extra]+[four(xx,yy,zz) for xx,yy,zz in zip(Xo,Yo,Zo)],axis=0);B=four(x,y,z)
 n=len(I);b=n-A.shape[0];assert b in (1,2,3)
 _,piv=rref(A,p)
 if len(piv)!=A.shape[0]:return None
 N=null(A,p);V=B@N%p
 if rank_mod(V,p)!=b:return None
 Q=null(V.T,p).T;assert Q.shape==(4-b,4)
 T=Q@B[:,piv]@invert(A[:,piv],p)%p
 ds=[]
 for i in range(r):
    xx,yy,zz=Xo[i].copy(),Yo[i].copy(),Zo[i].copy();orig=four(xx,yy,zz)
    Ti=T[:,l*q+4*i:l*q+4*(i+1)]
    for j in range(q+2*d):
        u,v,w=xx.copy(),yy.copy(),zz.copy()
        if j<q:u[j]+=1
        elif j<q+d:v[j-q]+=1
        else:w[j-q-d]+=1
        dA=(four(u,v,w)-orig)%p
        ds.append((Ti@dA@N%p).reshape(-1))
 for j in range(q):
    u=x.copy();u[j]+=1
    ds.append((Q@(four(u,y,z)-B)@N%p).reshape(-1))
 rank=rank_mod(np.array(ds).T,p);return b,rank,b*(4-b), (Y,Z,Xo,Yo,Zo,x,y,z)

def main():
 for p in (101,103):
  for s in (1,3):
   for q in (1,2,3):
    for d in (2,3,4):
     for seed in range(100,110):
      res=data(q,d,s,p,seed)
      if res and res[1]==res[2]:break
     print('DOMINANCE',p,'q,d,s',q,d,s,'seed',seed,'res',None if res is None else res[:3],flush=True)
     if res and res[1]==res[2]:break
if __name__=='__main__':main()
