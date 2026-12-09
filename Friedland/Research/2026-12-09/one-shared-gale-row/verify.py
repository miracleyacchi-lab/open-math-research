"""Exact finite-field checks of actual factors; no rank-dependent retries."""
import numpy as np
from numba import njit
@njit
def rank(A,p):
 A=A.copy()%p; h,w=A.shape;r=0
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

def params(a,m):
 r=(a*m*m+a+2*m-3)//(a+2*m-2);v=a*m-r;L=a+m-2;sig=r*L-m*v
 s,d=divmod(2*v,L);return r,v,L,sig,s,d

def equations(X,Z,Y,active):
 # All r independent radial evaluation constraints on EVERY slice.
 # First/third-factor arms only on active rows. This is the literal dual system.
 r,a=X.shape;m=Z.shape[1];q=Y.shape[1]
 eye=np.eye(q,dtype=np.int64);A=np.eye(a,dtype=np.int64);M=np.eye(m,dtype=np.int64)
 out=[]
 for i in range(r):
  out.extend(np.einsum('j,b,k->bjk',X[i],y,Z[i]).ravel() for y in eye)
  if i in active:
   out.extend(np.einsum('j,b,k->bjk',x,Y[i],Z[i]).ravel() for x in A)
   out.extend(np.einsum('j,b,k->bjk',X[i],Y[i],z).ravel() for z in M)
 return np.array(out,dtype=np.int64)

def check_support():
 n=0
 for a,m in [(9,9),(9,10),(11,12),(15,15),(17,30),(25,37)]:
  r,v,L,sig,s,d=params(a,m);rng=np.random.default_rng(2026120901+a*100+m)
  X=rng.integers(1,90,(r,a));Z=rng.integers(1,90,(r,m));Y=np.column_stack((np.ones(r,dtype=np.int64),np.arange(1,r+1,dtype=np.int64)))
  for t in sorted(set([2,s-1,s,s+1,a])):
   assert 2<=t<=a
   A=equations(X,Z,Y,set(range(t)))
   expected=max(0,2*v-t*L)
   got=[2*a*m-rank(A,P) for P in (1009,1013)]
   assert got==[expected]*2,(a,m,t,expected,got)
   n+=2
  print('two-column support',a,m,'r',r,'s',s,'d',d,'sigma',sig,flush=True)
 print('support checks',n,flush=True)

def check_shared():
 for a,m in [(9,9),(9,10),(11,12),(15,15)]:
  r,v,L,sig,s,d=params(a,m);p=m-2;I=set(range(s));k=s;J=set(range(s+1,r));rng=np.random.default_rng(2026120902+a*100+m)
  X=rng.integers(1,90,(r,a));Z=rng.integers(1,90,(r,m));Y=np.zeros((r,m),dtype=np.int64)
  Y[:s+1,p:]=np.column_stack((np.ones(s+1,dtype=np.int64),np.arange(1,s+2,dtype=np.int64)))
  Y[s:,:p]=rng.integers(1,90,(r-s,p))
  E=equations(X,Z,Y[:,p:],I);F=equations(X,Z,Y[:,:p],J);G=equations(X,Z,Y,set(range(r)))
  for P in (1009,1013):
   di=2*a*m-rank(E,P);dj=p*a*m-rank(F,P);df=a*m*m-rank(G,P)
   h=max(0,L-d-sig)
   assert di==d
   assert dj>=h and df>=max(0,di+dj-L)
   print('shared',a,m,P,'d',di,'h_expected',h,'h_actual',dj,'full_corank',df,flush=True)

def arithmetic():
 n=0;bad=0
 for a in range(9,302):
  for m in range(a,a+401):
   r,v,L,sig,s,d=params(a,m);assert 2<=s<a and s+1<=a and 0<=sig<a+2*m-2
   assert (r-s-1)*L==(m-2)*v+d+sig-L
   if d>0 and d+sig<L:bad+=1
   n+=1
 for j in range(1,1000):
  a=10*j+7;m=2*(a-2);r,v,L,sig,s,d=params(a,m);assert sig==0 and d>0 and d==3*L//5
 print('arithmetic',n,'pure capacity impossible',bad,'perfect family 999',flush=True)
if __name__=='__main__':
 arithmetic();check_support();check_shared()
