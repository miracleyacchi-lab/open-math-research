# Deterministic replay of the exceptional corner certificates
# NumPy PCG64, NumPy 2.3.5; primes 1009,1013. For each case at least one prime must pass.
import numpy as np
from itertools import product
from numba import njit
@njit
def echelon(M,p,prefix):
 n,m=M.shape
 piv=np.zeros((m,m),np.int64);used=np.zeros(m,np.int64);h=hp=0
 for i in range(n):
  v=M[i].copy()%p
  for j in range(m):
   x=v[j]
   if x==0:continue
   if used[j]:
    for k in range(j+1,m):v[k]=(v[k]-x*piv[j,k])%p
    v[j]=0
   else:
    inv=1;e=p-2;b=x
    while e:
     if e&1:inv=inv*b%p
     b=b*b%p;e//=2
    for k in range(j,m):piv[j,k]=v[k]*inv%p
    used[j]=1;h+=1;break
  if i+1==prefix:hp=h
  if h==m:
   if i+1<=prefix:hp=h
   break
 return h,hp
def kernel(X,d,p):
 A=np.array(X,dtype=np.int64).reshape(-1,d)%p;h=0;piv=[]
 for j in range(d):
  ids=np.flatnonzero(A[h:,j])
  if not len(ids):continue
  i=h+int(ids[0]);A[[h,i]]=A[[i,h]];A[h]=A[h]*pow(int(A[h,j]),-1,p)%p
  for k in range(len(A)):
   if k!=h:A[k]=(A[k]-A[k,j]*A[h])%p
  piv.append(j);h+=1
 V=[]
 for j in range(d):
  if j in piv:continue
  v=np.zeros(d,dtype=np.int64);v[j]=1
  for i,k in enumerate(piv):v[k]=-A[i,j]%p
  V.append(v)
 return V
def check(d,g,u,v):
 b,c=g+u,g+v;D=d*b*c-g*(d+b+c-2);q=(D+d-1)//d
 rng=np.random.default_rng(12312026+100000*d+1000*g+10*u+v)
 x=rng.integers(1,101,(g,d),dtype=np.int64);y=rng.integers(1,101,(q,b),dtype=np.int64);z=rng.integers(1,101,(q,c),dtype=np.int64)
 scores=[]
 for p in (1009,1013):
  cols=[]
  for i,j in product(range(b),range(c)):
   if i==j and i<g:continue
   R=[]
   if i<g:R.append(x[i])
   if j<g:R.append(x[j])
   for w in kernel(R,d,p):cols.append((y[:,i,None]*z[:,j,None]*w[None,:]).ravel()%p)
  M=np.array(cols,dtype=np.int64).T
  assert M.shape==(d*q,D)
  scores.append(echelon(M,p,d*(D//d)))
 assert any(h==D and hp==d*(D//d) for h,hp in scores),(d,g,u,v,D,scores)
 print(d,g,u,v,D,scores,flush=True)
if __name__=='__main__':
 import sys
 for d in map(int,sys.argv[1:]):
  for g in range(d+1,2*d):
   for u,v in product(range(d),repeat=2):
    if u<=v:check(d,g,u,v)
