"""Exact modular checks for quadratic grouped-basis reduction and Schur jets."""
import numpy as np
from itertools import product
from math import ceil
import sympy as sp
def rref(A,p):
 A=np.asarray(A,dtype=np.int64).copy()%p;m,n=A.shape;k=0;P=[]
 for j in range(n):
  if k==m:break
  v=np.flatnonzero(A[k:,j])
  if not len(v):continue
  i=k+int(v[0]);A[[i,k]]=A[[k,i]];A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
  col=A[:,j].copy();col[k]=0;A=(A-col[:,None]*A[k])%p;P.append(j);k+=1
 return A[:k],P

from numba import njit
@njit
def fast_rank(A,p):
 A=A.copy()%p;m,n=A.shape;k=0
 invs=np.zeros(p,dtype=np.int64);invs[1]=1
 for z in range(2,p):invs[z]=p-(p//z)*invs[p%z]%p
 for j in range(n):
  if k==m:break
  i=k
  while i<m and A[i,j]==0:i+=1
  if i==m:continue
  for l in range(j,n):A[k,l],A[i,l]=A[i,l],A[k,l]
  inv=invs[A[k,j]]
  for i in range(k+1,m):
   if A[i,j]:
    v=A[i,j]*inv%p
    for l in range(j,n):A[i,l]=(A[i,l]-v*A[k,l])%p
  k+=1
 return k
def rank(A,p):return fast_rank(np.asarray(A,dtype=np.int64),p)
def null(A,p):
 R,P=rref(A,p);F=[j for j in range(A.shape[1]) if j not in P];Z=np.zeros((len(F),A.shape[1]),dtype=np.int64);Z[np.arange(len(F)),F]=1
 if P:Z[:,P]=-R[:,F].T%p
 return Z

def data(dims,r,weights,p):
 a,b,c=dims;G=[[] for _ in range(r)]
 for i,j,k in product(range(a),range(b),range(c)):G[(weights[0][i]+weights[1][j]+weights[2][k])%r].append((i,j,k))
 Bs=[];Ks=[];Ls=[]
 for g in G:
  B=np.zeros((a+b+c,len(g)),dtype=np.int64)
  for l,(i,j,k) in enumerate(g):B[i,l]=B[a+j,l]=B[a+b+k,l]=1
  Bs.append(B);Ks.append(null(B,p));Ls.append(null(B.T,p))
 return G,Bs,Ks,Ls

def first_order(dims,r,D,coeff,p):
 a,b,c=dims;G,Bs,Ks,Ls=D;ks=np.cumsum([0]+[len(K) for K in Ks]);ls=np.cumsum([0]+[len(L) for L in Ls]);M=np.zeros((ls[-1],ks[-1]),dtype=np.int64)
 for d,g in enumerate(G):
  if not len(Ks[d]):continue
  B=Bs[d];I=np.asarray(g,dtype=np.int64).reshape(-1,3)
  for h,(u,v,w) in coeff.items():
   e=(d+h)%r;F=B.copy();F[:a]*=(v[I[:,1]]+w[I[:,2]])[None,:];F[a:a+b]*=(u[I[:,0]]+w[I[:,2]])[None,:];F[a+b:]*=(u[I[:,0]]+v[I[:,1]])[None,:];F%=p
   V=F@Ks[d].T%p;M[ls[e]:ls[e+1],ks[d]:ks[d+1]]=(M[ls[e]:ls[e+1],ks[d]:ks[d+1]]+Ls[e]@V)%p
   assert np.all((V[:a].sum(0)-V[a:a+b].sum(0))%p==0)
   assert np.all((V[:a].sum(0)-V[a+b:].sum(0))%p==0)
 return M

def literal(dims,r,weights,coeff,p,eps):
 z=pow(int(sp.primitive_root(p)),(p-1)//r,p);assert pow(z,r,p)==1
 powers=np.array([[pow(z,i*j,p) for j in range(r)] for i in range(r)],dtype=np.int64);F=[]
 for k,ww in enumerate(weights):
  arr=powers[:,np.array(ww)%r].copy();perturb=np.zeros_like(arr)
  for h,co in coeff.items():perturb=(perturb+powers[:,h,None]*co[k][None,:])%p
  F.append(arr*(1+eps*perturb)%p)
 a,b,c=dims;X,Y,Z=F
 return np.concatenate([np.einsum('ia,ib,ic->iabc',u,v,w).reshape(-1,a*b*c) for x,y,z in zip(X,Y,Z) for u,v,w in [(np.eye(a,dtype=np.int64),np.tile(y,(a,1)),np.tile(z,(a,1))),(np.tile(x,(b,1)),np.eye(b,dtype=np.int64),np.tile(z,(b,1))),(np.tile(x,(c,1)),np.tile(y,(c,1)),np.eye(c,dtype=np.int64))]])%p

def getprime(r):
 p=((1008+r-1)//r)*r+1
 while not sp.isprime(p):p+=r
 return int(p)


# Use a different module name when invoked as __main__; import above resolves previous verify.py.
def inv(A,p):
 n=len(A); R,P=rref(np.concatenate([A,np.eye(n,dtype=np.int64)],axis=1),p)
 assert P==list(range(n));return R[:,n:]

def jac(X,Y,Z,p):
 a,b,c=X.shape[1],Y.shape[1],Z.shape[1]
 return np.concatenate([np.einsum('ia,ib,ic->iabc',u,v,w).reshape(-1,a*b*c) for x,y,z in zip(X,Y,Z) for u,v,w in [(np.eye(a,dtype=np.int64),np.tile(y,(a,1)),np.tile(z,(a,1))),(np.tile(x,(b,1)),np.eye(b,dtype=np.int64),np.tile(z,(b,1))),(np.tile(x,(c,1)),np.tile(y,(c,1)),np.eye(c,dtype=np.int64))]])%p

def grouped(a,b,c,q,p,rng,t=0):
 B,C=b-q,c-q;Xs=[];Us=[];Vs=[];xs=[];ys=[];zs=[];y0=[];z0=[]
 for j in range(q):
  while True:
   X=rng.integers(0,p,(a,a));
   if rank(X,p)==a:break
  Xi=inv(X,p);u=rng.integers(0,p,(a,B));v=rng.integers(0,p,(a,C));Xs.append(X)
  Us.append([(X*u[:,l][None,:])@Xi%p for l in range(B)])
  Vs.append([(X*v[:,l][None,:])@Xi%p for l in range(C)])
  for i in range(a):
   e=np.eye(q,dtype=np.int64)[j];xs.append(X[:,i]);ys.append(np.r_[e,u[i]]);zs.append(np.r_[e,v[i]]);y0.append(np.r_[e,np.zeros(B,dtype=np.int64)]);z0.append(np.r_[e,np.zeros(C,dtype=np.int64)])
 cols=[];I=np.eye(a,dtype=np.int64)
 for j in range(q):
  for i in range(a):
   cols.append(np.stack([((ys[j*a+i][q+l]*I-Us[j][l])@(zs[j*a+i][q+m]*I-Vs[j][m]))%p for l in range(B) for m in range(C)],axis=1).reshape(a*B*C,a))
 for j,k in product(range(q),repeat=2):
  if j!=k:cols.append(np.stack([(Vs[j][m]@Us[k][l]-Us[k][l]@Vs[j][m])%p for l in range(B) for m in range(C)],axis=1).reshape(a*B*C,a))
 for _ in range(t):
  x=rng.integers(0,p,a);y=rng.integers(0,p,B);z=rng.integers(0,p,C)
  cols.append(jac(x[None,:],y[None,:],z[None,:],p).T)
  for j in range(q):
   cols.append(np.einsum('al,m->alm',np.stack([U@x%p for U in Us[j]],axis=1),z).reshape(-1,1)%p)
   cols.append(np.einsum('am,l->alm',np.stack([V@x%p for V in Vs[j]],axis=1),y).reshape(-1,1)%p)
  xs.append(x);ys.append(np.r_[np.zeros(q,dtype=np.int64),y]);zs.append(np.r_[np.zeros(q,dtype=np.int64),z]);y0.append(ys[-1]);z0.append(zs[-1])
 R=np.concatenate(cols,axis=1);g=rank(R,p);base=a*(b*c-B*C)
 X,Y,Z,Y0,Z0=map(np.array,(xs,ys,zs,y0,z0));J0=jac(X[:a*q],Y0[:a*q],Z0[:a*q],p)
 assert rank(J0,p)==base
 for eps in (1,2):
  assert rank(jac(X,(Y0+eps*(Y-Y0))%p,(Z0+eps*(Z-Z0))%p,p),p)==base+g
 return base,g,a*b*c

# S2 induced map on ker S1 -> coker S1, without a full symbolic inverse.
def schur2(J0,J1,J2,p):
 _,P=rref(J0,p);_,Q=rref(J0[:,P].T,p);P=np.array(P,dtype=int);Q=np.array(Q,dtype=int)
 F=np.array([i for i in range(J0.shape[1]) if i not in set(P)],dtype=int);H=np.array([i for i in range(J0.shape[0]) if i not in set(Q)],dtype=int)
 A=J0[np.ix_(Q,P)];Ai=inv(A,p)
 # right kernel K with free coordinates F, left kernel L with free rows H
 K=np.zeros((J0.shape[1],len(F)),dtype=np.int64);K[F]=np.eye(len(F),dtype=np.int64);K[P]=-Ai@J0[np.ix_(Q,F)]%p
 L=np.zeros((len(H),J0.shape[0]),dtype=np.int64);L[:,H]=np.eye(len(H),dtype=np.int64);L[:,Q]=-J0[np.ix_(H,P)]@Ai%p
 assert np.all(J0@K%p==0) and np.all(L@J0%p==0)
 V=J1@K%p;W=L@J1%p;S1=L@V%p;S2=(L@(J2@K%p)-(W[:,P]@Ai%p)@V[Q])%p
 K1=null(S1,p).T;L1=null(S1.T,p)
 g1=S1.shape[1]-K1.shape[1];g2=rank((L1@S2%p)@K1%p,p)
 return len(P),g1,g2

def main():
 rng=np.random.default_rng(6120611)
 for dims in [(5,5,5),(6,6,6),(8,8,8),(5,8,9),(5,9,10),(6,8,10),(3,3,3),(3,5,5)]:
  a,b,c=dims;N=a*b*c;r=ceil(N/(a+b+c-2));p=getprime(r);ww=[np.arange(a),a*np.arange(b),a*b*np.arange(c)];co={h:tuple(rng.integers(0,p,n) for n in dims) for h in range(r)}
  J0=literal(dims,r,ww,co,p,0);Jp=literal(dims,r,ww,co,p,1);Jm=literal(dims,r,ww,co,p,-1);half=pow(2,-1,p);J1=(Jp-Jm)*half%p;J2=((Jp+Jm)*half-J0)%p
  base,g1,g2=schur2(J0,J1,J2,p);actual=rank(Jp,p);assert base+g1+g2<=N # rank at special eps can drop; record separately
  print('jet',dims,r,p,'base',base,'gain1',g1,'gain2',g2,'bound',base+g1+g2,'literal',actual,'N',N,flush=True)
 for p in (1009,1013):
  for a,b,c,q in [(3,3,3,1),(3,5,5,2),(4,4,4,2),(5,5,5,2),(6,6,6,2),(8,8,8,3),(5,7,8,3),(6,7,9,3),(5,6,7,1)]:
   base,g,N=grouped(a,b,c,q,p,rng);print('group',a,b,c,q,p,'base',base,'gain2',g,'rank',base+g,'N',N,'cap',a*q*(a+q-2),flush=True)
  for a,b,c in [(3,3,3),(3,5,5),(3,5,6),(4,4,5),(5,5,5),(5,5,6),(5,6,7),(5,7,8),(6,6,6),(6,7,9),(7,7,8),(8,8,8),(5,8,9),(5,9,10),(6,8,10),(5,5,16)]:
   N=a*b*c;s=a+b+c-2;r=(N+s-1)//s;q,t=divmod(r,a);base,g,N=grouped(a,b,c,q,p,rng,t);print('critical',a,b,c,r,q,t,p,'base',base,'gain',g,'rank',base+g,'N',N,'slack',r*s-N,flush=True)
if __name__=='__main__':main()
