"""Exact modular tests; no rank-dependent retries. Python 3, numpy, numba, sympy."""
import numpy as np
from numba import njit
from sympy import Matrix
from itertools import product
@njit
def rank(A,p):
    A=A.copy()%p; h,w=A.shape; r=0
    for j in range(w):
        if r==h:break
        k=r
        while k<h and A[k,j]==0:k+=1
        if k==h:continue
        tmp=A[r].copy();A[r]=A[k];A[k]=tmp
        z=A[r,j];v=1;e=p-2
        while e:
            if e%2:v=v*z%p
            z=z*z%p;e//=2
        for l in range(j,w):A[r,l]=A[r,l]*v%p
        for k in range(r+1,h):
            z=A[k,j]
            if z:
                for l in range(j,w):A[k,l]=(A[k,l]-z*A[r,l])%p
        r+=1
    return r

def jac(X,Y,Z,radial=True):
    a=X.shape[1];b=Y.shape[1];c=Z.shape[1]
    I=np.eye(b,dtype=np.int64);J=np.eye(c,dtype=np.int64);K=np.eye(a,dtype=np.int64)
    cols=[]
    for x,y,z in zip(X,Y,Z):
        cols.extend(np.einsum('i,j,k->ijk',x,u,z).ravel() for u in I)
        cols.extend(np.einsum('i,j,k->ijk',x,y,v).ravel() for v in J)
        if radial:cols.extend(np.einsum('i,j,k->ijk',u,y,z).ravel() for u in K)
    return np.array(cols,dtype=np.int64).T

from sympy import symbols, expand

def params(a,m):
 p=m-2;r=(a*m*m+a+2*m-3)//(a+2*m-2);H=p*m-r;D=2*p;t=(2*H+D-1)//D;s=(H+D-2)//(D-1)
 G=[(2,t)]*(a//2) if a%2==0 else [(2,t)]*((a-3)//2)+[(3,3*s)]
 assert 2<=t<=p and (a%2==0 or 2*s<=p) and sum(n for _,n in G)<=r
 return p,r,G

def local(t,p,c,d):
 X=[];Y=[];Z=[];B=np.eye(p,dtype=np.int64);C=np.eye(c,dtype=np.int64)
 def mark(x,y,z): X.append(x);Y.append(y);Z.append(z)
 def probe(y,z):mark(np.zeros(d,dtype=np.int64),y,z)
 if d==2:
  for i in range(t):mark(np.array([1,i+1]),B[i],C[i])
  for i in range(t,p):
   for j in range(t,c):probe(B[i],C[j])
  left=[];count=0
  for orient,num in [(0,c-t),(1,p-t)]:
   for h in range(num):
    inds=list(range(t));i=t+h
    if t%2:
     k=count%2;count+=1;inds.remove(k);left.append((B[k],C[i]) if orient==0 else (B[i],C[k]))
    for j in range(0,len(inds),2):
     v,w=inds[j:j+2];probe(B[v]+B[w],C[i]) if orient==0 else probe(B[i],C[v]+C[w])
  for j in range(0,len(left),2):
   y,z=left[j]
   if j+1<len(left):y=y+left[j+1][0];z=z+left[j+1][1]
   probe(y,z)
  assert len(X)==t+(2*p*c-t*(p+c)+1)//2
 else:
  s=t//3
  for h in range(s):
   basis=np.eye(3,dtype=np.int64)+h*np.ones((3,3),dtype=np.int64)
   for x,y,z in zip(basis,[B[2*h],B[2*h+1],B[2*h]+B[2*h+1]],[C[2*h],C[2*h+1],C[2*h]+C[2*h+1]]):mark(x,y,z)
  for h in range(s):
   for j in range(2*s,c):probe(B[2*h]+2*B[2*h+1],C[j])
   for i in range(2*s,p):probe(B[i],C[2*h]+2*C[2*h+1])
  for i in range(2*s,p):
   for j in range(2*s,c):probe(B[i],C[j])
  assert len(X)==t+p*c-s*(p+c)
 return jac(np.array(X),np.array(Y),np.array(Z))

def exact_local():
 w=np.array([[1,0],[0,1],[1,1]]);I=np.eye(2,dtype=np.int64);X=np.r_[np.eye(3,dtype=np.int64),[[6,2,9],[9,0,1],[1,1,5]]]
 C=np.array([np.einsum('i,j,k->ijk',X[i],w[i],u).ravel() for i in range(3) for u in I]+[np.einsum('i,j,k->ijk',X[3+i],u,w[i]).ravel() for i in range(3) for u in I]).T
 det=int(Matrix(C).det());assert abs(det)==378;print('cross determinant',det,flush=True)
 a,k,d=symbols('a k d');assert expand(d*(a-2)*(a*k-1)-(a*d+2)*((a-4)*k-5)-2*(a*k*(d-1)+2*a*d+d+4*k+5))==0
 n=0; tight=None
 for a in range(9,302):
  for m in range(a,a+701):
   p,r,G=params(a,m);gap=r-sum(t for _,t in G);n+=1
   if gap==0 and tight is None:tight=(a,m,r,G)
 for a in range(6,302,2):
  for m in [a,a+1,a*a,a*a+1,10**9+a]:params(a,m);n+=1
 print('arithmetic controls',n,'first tight',tight,flush=True)
 n=0
 for t in range(2,8):
  for U in range(3):
   for V in range(3):
    p=t+U;c=t+V;M=local(t,p,c,2)
    for prime in (1009,1013):assert rank(M,prime)==2*p*c;n+=1
 for s in range(1,7):
  for U,V in [(0,0),(0,1),(1,0),(1,2)]:
   p=2*s+U;c=2*s+V;M=local(3*s,p,c,3)
   for prime in (1009,1013):assert rank(M,prime)==3*p*c;n+=1
 print('constructed local ranks',n,flush=True)

def global_check(a,m):
 p,r,G=params(a,m);rng=np.random.default_rng(20261209+a*100+m);X=np.zeros((r,a),dtype=np.int64);Y=rng.integers(1,97,(r,p));Z=rng.integers(1,97,(r,m));j=k=0
 for d,t in G:X[j:j+t,k:k+d]=rng.integers(1,97,(t,d));j+=t;k+=d
 J=jac(X,Y,Z);n=0
 for prime in (1009,1013):
  got=rank(J,prime);assert got==a*p*m,(a,m,prime,got);n+=1
 print('shared actual grouped',a,m,'r',r,'rank',a*p*m,'checks',n,flush=True)

if __name__=='__main__':
 exact_local()
 for a,m in [(9,9),(11,12),(15,15)]:global_check(a,m)
