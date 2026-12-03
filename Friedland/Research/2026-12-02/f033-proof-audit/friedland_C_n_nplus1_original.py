#!/usr/bin/env python3
"""Direct original three-factor tangent mod p for C(n,n+1).
Independently compares original Jacobian rank and compressed 2n residual.
"""
import sys, numpy as np
from numba import njit
from friedland_C_n_nplus1_residual import residual

@njit

def rank_mod(A,p,inv):
  n,m=A.shape;r=0
  for j in range(m):
    if r==n:break
    i=r
    while i<n and A[i,j]==0:i+=1
    if i==n:continue
    for k in range(j,m):
      tmp=A[r,k];A[r,k]=A[i,k];A[i,k]=tmp
    z=inv[A[r,j]]
    for k in range(j,m):A[r,k]=A[r,k]*z%p
    for i in range(r+1,n):
      z=A[i,j]
      if z:
        for k in range(j,m):A[i,k]=(A[i,k]-z*A[r,k])%p
    r+=1
  return r

def original(n,p):
  m=n+1;R=(n-2)*m;r=m+R
  cols=r*(2*m+n);rows=n*m*m
  A=np.zeros((rows,cols),dtype=np.int64)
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
    lam=t+1;off=(m+t)*(2*m+n)
    x=np.array([pow(lam,i,p) for i in range(m)], dtype=np.int64)
    y=np.array([pow(lam,m*j,p) for j in range(m)], dtype=np.int64)
    for i in range(m):
      for j in range(m):
        v=x[i]*y[j]%p
        for k in range(n):A[(i*m+j)*n+k,off+2*m+k]=v
  inv=np.zeros(p,dtype=np.int64); inv[1:]=[pow(i,-1,p) for i in range(1,p)]
  rr=rank_mod(A,p,inv)
  rres,_,_=residual(n,p,False)
  assert rr==rows-(2*n-rres),(n,rr,rows,rres)
  print(f'C_n_nplus1_ORIGINAL n={n}, p={p}, format={m}x{m}x{n}, terms={r}, tangent={rows}x{cols}, rank={rr}, residual={rres}/{2*n}')

if __name__=='__main__':
 for n in list(map(int,sys.argv[1:])) or list(range(3,9)):
  original(n,1009)
