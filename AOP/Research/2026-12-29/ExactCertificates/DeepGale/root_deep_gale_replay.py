#!/usr/bin/env python3
import numpy as np,json
from pathlib import Path
p=251
def rr(A):
 A=np.array(A,dtype=np.int64)%p; pv=[];h=0
 for j in range(A.shape[1]):
  k=np.flatnonzero(A[h:,j])
  if not len(k):continue
  k=h+int(k[0]);A[[h,k]]=A[[k,h]];A[h,j:]=A[h,j:]*pow(int(A[h,j]),-1,p)%p
  z=A[:,j].copy();z[h]=0;A[:,j:]=(A[:,j:]-z[:,None]*A[h,j:])%p
  pv.append(j);h+=1
  if h==len(A):break
 return A,pv
def ns(A):
 R,pv=rr(A);n=R.shape[1];out=[]
 for j in range(n):
  if j in pv:continue
  v=np.zeros(n,dtype=np.int64);v[j]=1;v[pv]=-R[:len(pv),j]%p;out.append(v)
 return np.array(out,dtype=np.int64)
def run(a,b,c,r,exp,aff):
 k=r-c;seed=901
 def v(n):
  nonlocal seed
  o=[]
  for j in range(n):seed=(1664525*seed+1013904223)%2**32;o.append((seed>>8)%p)
  return o
 pts=[(v(a),v(b),v(k)) for _ in range(r)]
 W=ns([np.kron(x,y) for x,y,g in pts]);D=len(W);d=D-a-b+2
 assert D==a*b-r and len(rr([g for x,y,g in pts])[1])==k
 rows=[]
 for x,y,g in pts:
  T=np.array([np.kron(t,y) for t in np.eye(a,dtype=int)]+[np.kron(x,t) for t in np.eye(b,dtype=int)])
  N=ns(T@W.T);assert len(N)==d
  rows.extend(np.kron(u,g) for u in N)
 got=len(rr(rows)[1]);assert got==exp and a*b*c-r*d+got==aff
 assert aff==min(a*b*c,r*(a+b+c-2))
 # save actual x,y,G fixed; last factor basis from kernel G^T, all columns nonzero check
 Z=ns(np.array([g for x,y,g in pts]).T)
 assert Z.shape==(c,r) and np.all(np.any(Z,axis=0))
 Path(f"literal_{a}_{b}_{c}_{r}.json").write_text(json.dumps({"dims":[a,b,c],"r":r,"p":p,"g":[g for x,y,g in pts],"x":[x for x,y,g in pts],"y":[y for x,y,g in pts],"z":Z.T.tolist(),"gale_rank":got,"affine_rank":aff},separators=(",",":"))+"\n")
 print("PASS actual",a,b,c,r,"Gale",got,"affine",aff,"nonzero physical last factors")
run(6,9,26,36,180,1404)
run(7,17,72,91,532,8554)
run(7,17,72,92,460,8568)
