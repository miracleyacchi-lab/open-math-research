#!/usr/bin/env python3
import json,sys,numpy as np
from pathlib import Path
def rank(A,p):
 A=np.array(A,dtype=np.int64)%p;r=0
 for j in range(A.shape[1]):
  k=np.flatnonzero(A[r:,j])
  if len(k)==0:continue
  k=r+int(k[0]); A[[r,k]]=A[[k,r]]
  A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
  A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%p
  r+=1
  if r==A.shape[0]:break
 return r
def run(dims,points,p,expected):
 a,b,c=dims;cols=[]
 assert len(points)>0
 for u,v,w in points:
  assert [len(u),len(v),len(w)]==[a,b,c] and all(any(t) for t in (u,v,w))
  for e in np.eye(a,dtype=np.int64):cols.append(np.einsum('i,j,k->ijk',e,v,w).reshape(-1))
  for e in np.eye(b,dtype=np.int64):cols.append(np.einsum('i,j,k->ijk',u,e,w).reshape(-1))
  for e in np.eye(c,dtype=np.int64):cols.append(np.einsum('i,j,k->ijk',u,v,e).reshape(-1))
 r=rank(cols,p);assert r==expected==min(a*b*c,len(points)*(a+b+c-2))
 print("PASS raw literal tangent",dims,"points",len(points),"mod",p,"rank",r)
x=json.load(open(sys.argv[1]))
for case in x['cases']:run(case['dimensions'],case['actual_factor_vectors_mod1009'],1009,case['expected'])
seed=901
def v(n):
 global seed
 out=[]
 for _ in range(n):
  seed=(1664525*seed+1013904223)%2**32;out.append((seed>>8)%251)
 return out
pts=[]
for l in range(10):
 for h in range(3):
  u=v(6); y=[int(j==l) for j in range(10)];w=v(14);y[(l+1)%10]=h;pts.append([u,y,w])
Path("sparse_6_10_14_literal.json").write_text(json.dumps({"dims":[6,10,14],"p":251,"rank":30,"expected":840,"points":pts},separators=(",",":"))+"\n")
run([6,10,14],pts,251,840)
