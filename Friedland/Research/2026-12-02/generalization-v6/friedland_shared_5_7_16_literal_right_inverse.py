#!/usr/bin/env python3
"""Exact GF101 right-inverse proof for the frozen 5x7x16 shared-mark factors.
Reconstruct every tangent entry; Gaussian-Jordan right inverse verifies A*B=I.
No floating-point numerical rank and no unproved infinite-family claim.
"""
import json,argparse,hashlib
from pathlib import Path
import numpy as np

P=101
DATA=Path(__file__).with_name('friedland_shared_5_7_16_literal_factors.json')

def tangent(factors):
 a,b,c=5,7,16;r=len(factors)
 A=np.zeros((a*b*c,r*(a+b+c)),dtype=np.int64)
 for t,(x,y,z) in enumerate(factors):
  assert len(x)==a and len(y)==b and len(z)==c
  off=t*(a+b+c)
  for i in range(a):
   for j in range(b):
    for k in range(c):
     row=(i*b+j)*c+k
     A[row,off+i]=y[j]*z[k]%P
     A[row,off+a+j]=x[i]*z[k]%P
     A[row,off+a+b+k]=x[i]*y[j]%P
 return A

def right_inverse(A):
 rows,cols=A.shape
 aug=np.concatenate([A,np.eye(rows,dtype=np.int64)],axis=1)%P
 pivots=[];rank=0
 for col in range(cols):
  if rank==rows:break
  pos=np.flatnonzero(aug[rank:,col]);
  if not len(pos):continue
  k=rank+int(pos[0]);aug[[rank,k]]=aug[[k,rank]]
  mult=pow(int(aug[rank,col]),-1,P)
  if mult!=1:aug[rank,col:]=aug[rank,col:]*mult%P
  nz=np.flatnonzero(aug[:,col]);nz=nz[nz!=rank]
  if len(nz):
   cs=aug[nz,col].copy()
   aug[nz,col:]=(aug[nz,col:]-cs[:,None]*aug[rank,col:])%P
  pivots.append(col)
  rank+=1
  if rank%100==0:print('PIVOT_PROGRESS',rank,flush=True)
 assert rank==rows,(rank,rows)
 B=np.zeros((cols,rows),dtype=np.int64)
 B[pivots,:]=aug[:rows,cols:]
 assert np.array_equal(A@B %P,np.eye(rows,dtype=np.int64)), 'AB!=I'
 return B,pivots

def main():
 data=json.loads(DATA.read_text())
 assert data['format']==[5,7,16] and data['prime']==101 and len(data['factors'])==22
 assert all(0<=v<P for p in data['factors'] for vec in p for v in vec)
 A=tangent(data['factors'])
 assert A.shape==(560,616)
 B,piv=right_inverse(A)
 factors_bytes=json.dumps(data['factors'],separators=(',',':')).encode()
 print('LITERAL_FACTOR_SHA256',hashlib.sha256(factors_bytes).hexdigest(),flush=True)
 print('A_SHAPE',*A.shape,'B_SHAPE',*B.shape,flush=True)
 print('RIGHT_INVERSE_ALL_ENTRIES_GF101_VERIFIED',560*560,flush=True)
 print('DIFFERENTIAL_COMPLEX_SURJECTIVITY_FOR_SINGLE_5x7x16_FORMAT',flush=True)
 print('LEAN_NOT_CHECKED_ALL_DIMENSIONS_NOT_PROVED',flush=True)

if __name__=='__main__':main()
