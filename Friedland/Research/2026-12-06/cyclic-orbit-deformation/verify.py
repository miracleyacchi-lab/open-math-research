"""Exact cyclic-orbit tangent decomposition and actual first-order repair."""
import numpy as np
from itertools import product
from math import gcd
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

def rank(A,p):return len(rref(A,p)[1])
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

def main():
 rng=np.random.default_rng(6120607);cases=[(3,3,3),(3,5,5),(5,5,5),(5,5,6),(5,6,7),(5,7,8),(6,6,6),(6,7,9),(7,7,7),(7,7,8),(5,5,16),(8,8,8),(5,9,10),(5,8,9),(6,8,10),(5,10,20)];n=full=0
 for dims in cases:
  a,b,c=dims;d=a+b+c-2;N=a*b*c;r=(N+d-1)//d;p=getprime(r)
  baselines=[('radix',[np.arange(a),a*np.arange(b),a*b*np.arange(c)])];units=[i for i in range(1,r) if gcd(i,r)==1];best=None
  for s in range(25):
   steps=rng.choice(units,3);ww=[int(k)*np.arange(n) for k,n in zip(steps,dims)];D=data(dims,r,ww,p);delta=sum(map(len,D[2]));
   if best is None or delta<best[0]:best=(delta,ww,D)
  baselines.append(('AP-best-of-25',best[1]))
  for name,ww in baselines:
   D=data(dims,r,ww,p);delta=sum(map(len,D[2]));assert sum(map(len,D[0]))==N
   coeff={h:tuple(rng.integers(0,p,n) for n in dims) for h in range(r)}
   assert rank(first_order(dims,r,D,{0:coeff[0]},p),p)==0
   M=first_order(dims,r,D,coeff,p);gain=rank(M,p);assert rank(M.T,p)==gain
   J0=literal(dims,r,ww,{},p,0);assert rank(J0,p)==N-delta
   J1=literal(dims,r,ww,coeff,p,1);actual=rank(J1,p)
   if gain==delta and actual==N:full+=1
   n+=1;print('case',dims,'r',r,'p',p,name,'base_def',delta,'first_gain',gain,'actual_rank_eps1',actual,'N',N,'steps',[int(w[1]-w[0]) for w in ww],flush=True)
 print('completed',n,'first-order full + literal eps1 full',full,flush=True)
if __name__=='__main__':main()
