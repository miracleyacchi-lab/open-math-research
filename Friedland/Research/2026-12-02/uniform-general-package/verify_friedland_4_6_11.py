#!/usr/bin/env python3
"""Independent dense Gaussian / right-inverse audit of the found GF(3) 4x6x11 witness.
This is a finite certificate, not a proof of an infinite family.
"""
import json,numpy as np
from pathlib import Path
p=Path(__file__).with_name('friedland_4_6_11_GF3_witness.json')
d=json.loads(p.read_text());a,b,c=d['dims'];r=d['r'];P=d['field'];assert P==3
F=[]
for x,y,z in d['factors']:
 X=[x//(P**i)%P for i in range(a)]
 Y=[y//(P**j)%P for j in range(b)]
 Z=[z//(P**k)%P for k in range(c)]
 F.append((X,Y,Z))
N=a*b*c; W=r*(a+b+c)
A=np.zeros((N,W),dtype=np.int64)
for t,(x,y,z) in enumerate(F):
 off=t*(a+b+c)
 for i in range(a):
  for j in range(b):
   for k in range(c):
    ix=(i*b+j)*c+k
    A[ix,off+i]=y[j]*z[k]%P
    A[ix,off+a+j]=x[i]*z[k]%P
    A[ix,off+a+b+k]=x[i]*y[j]%P
M=np.concatenate([A,np.eye(N,dtype=np.int64)],axis=1)
rank=0; pivots=[]
for col in range(W):
 if rank==N:break
 potential=np.flatnonzero(M[rank:,col]);
 if len(potential)==0:continue
 row=rank+int(potential[0]);M[[rank,row]]=M[[row,rank]]
 M[rank]=(M[rank]*pow(int(M[rank,col]),-1,P))%P
 ix=np.flatnonzero(M[:,col]);ix=ix[ix!=rank]
 if ix.size:M[ix]=(M[ix]-M[ix,col,None]*M[rank])%P
 pivots.append(col);rank+=1
assert rank==N,(rank,N)
B=np.zeros((W,N),dtype=np.int64)
for j,col in enumerate(pivots):B[col]=M[j,W:]
assert np.array_equal((A@B)%P,np.eye(N,dtype=np.int64))
print(f'FINITE_A4B6C11_GF3_FULL_RIGHT_INVERSE_PASS rows={N} cols={W} rank={rank} AB_I_entries={N*N}')
