"""Independent integer finite-field rank certificates, all residue bases."""
from random import Random
from itertools import combinations_with_replacement
import numpy as np
from numba import njit

@njit
def rank(A,p):
 A=A.copy()%p;m,n=A.shape;k=0
 for j in range(n):
  z=k
  while z<m and A[z,j]==0:z+=1
  if z==m:continue
  row=A[z].copy();A[z]=A[k];A[k]=row
  u=A[k,j];inv=1;e=p-2
  while e:
   if e%2:inv=inv*u%p
   u=u*u%p;e//=2
  for i in range(k+1,m):
   x=A[i,j]*inv%p
   if x:
    for v in range(j,n):A[i,v]=(A[i,v]-x*A[k,v])%p
  k+=1
  if k==m:break
 return k

def check(q,t,a,b,d,p):
 r=(a-t)*(b-t)+t-d;l=q*t+1;h=a+b-2
 seed=100000000*q+1000000*t+10000*a+100*b+2*d+p*100000000000
 rng=Random(seed)
 X=np.zeros((r-l,a),np.int64);Y=np.zeros((r-l,b),np.int64)
 for i in range(r-l):
  X[i]=[rng.randrange(p) for _ in range(a)]
  Y[i]=[rng.randrange(p) for _ in range(b)]
 W=(X[:,:,None]*Y[:,None,:]).reshape(r-l,a*b)%p
 arms=list(range(1,b))+[i*b for i in range(1,a)]
 coords=[]
 for i in range(q):
  T=set(range(1+i*t,1+(i+1)*t))
  coords.append([j*b+k for j in range(a) for k in range(b) if j not in T and k not in T and not(j==k and j<l)])
 m=q*(r-l);A=np.zeros((m+h,sum(map(len,coords))),np.int64);off=0
 for i,C in enumerate(coords):
  A[i*(r-l):(i+1)*(r-l),off:off+len(C)]=W[:,C]
  for j,k in enumerate(C):
   if k in arms:A[m+arms.index(k),off+j]=1
  off+=len(C)
 assert rank(A[:m],p)==m
 assert rank(A,p)==m+min(q*d,h),(q,t,a,b,d,p)

if __name__=='__main__':
 total=0
 for q,t in [(3,2),(3,1),(3,3),(4,1),(4,2),(5,1)]:
  n=0
  for a,b in combinations_with_replacement(range(q*t+1,q*t+q+1),2):
   h=a+b-2
   for d in sorted({h//q,(h+q-1)//q}):
    for p in (1009,1013):check(q,t,a,b,d,p);n+=1
  print(q,t,n,'PASS');total+=n
 print('BASE_REPLAY_TOTAL',total)
