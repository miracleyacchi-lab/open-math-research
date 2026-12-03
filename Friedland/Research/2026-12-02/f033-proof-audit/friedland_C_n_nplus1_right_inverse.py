#!/usr/bin/env python3
"""Exact full AB=I mod p audit for the original marked C(n,n+1) 3-tensor.
No floats, randomness or precomputed inverse. n=3..6 intended.
"""
import sys
import numpy as np

def build(n,p):
 m=n+1;R=(n-2)*m;r=m+R
 A=np.zeros((n*m*m,r*(2*m+n)),dtype=np.int64)
 for t in range(m):
  off=t*(2*m+n)
  z=[int(k==t) if t<n else 1 for k in range(n)]
  for i in range(m):
   for j in range(m):
    for k in range(n):
     row=(i*m+j)*n+k
     if j==t:A[row,off+i]=z[k]
     if i==t:A[row,off+m+j]=z[k]
     if i==j==t:A[row,off+2*m+k]=1
 for t in range(R):
  l=t+1;off=(m+t)*(2*m+n)
  xx=[pow(l,i,p) for i in range(m)]
  yy=[pow(l,m*j,p) for j in range(m)]
  for i in range(m):
   for j in range(m):
    v=xx[i]*yy[j]%p
    for k in range(n):A[(i*m+j)*n+k,off+2*m+k]=v
 return A

def audit(n,p=1009):
 A=build(n,p); N,L=A.shape
 U=np.hstack([A,np.eye(N,dtype=np.int64)])
 pos=0;piv=[]
 inverses=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
 for col in range(L):
  if pos==N:break
  q=next((j for j in range(pos,N) if U[j,col]),None)
  if q is None:continue
  if q!=pos:U[[q,pos],:]=U[[pos,q],:]
  inv=inverses[U[pos,col]]
  U[pos,col:]=U[pos,col:]*inv%p
  coeff=U[:,col].copy(); coeff[pos]=0
  active=np.flatnonzero(coeff)
  U[active,col:]=(U[active,col:]-coeff[active,None]*U[pos,col:])%p
  piv.append(col);pos+=1
 assert pos==N,(n,pos,N)
 B=np.zeros((L,N),dtype=np.int64)
 B[piv,:]=U[:N,L:]
 check=(A@B)%p
 assert np.array_equal(check,np.eye(N,dtype=np.int64)),(n,check)
 print('C_N_NPLUS1_ORIGINAL_RIGHT_INVERSE_CERTIFICATE',
       f'n={n} p={p} A={N}x{L} B={L}x{N} verified_entries={N*N} rank={N}',flush=True)

if __name__=='__main__':
 for n in list(map(int,sys.argv[1:])) or [3,4,5,6]:audit(n)
