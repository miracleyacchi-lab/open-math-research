#!/usr/bin/env python3
"""Explicit width-two border constructions for arbitrary a (even, or odd >=7).
This script checks finite reductions mod 101; see proof for the unbounded theorem.
"""
import numpy as np, subprocess, tempfile
from pathlib import Path
from five_control import rank,control,P
ROOT=Path(__file__).resolve().parent
X5=np.array([[47,51,76,95,3],[14,83,95,25,31],[87,42,27,83,25],[41,65,55,8,2]],dtype=np.int64)
Y5=np.array([[87,76],[84,54],[82,33],[45,79]],dtype=np.int64)
Z5=np.array([[12,30],[12,45],[98,13],[38,40]],dtype=np.int64)

def construct(a,m,seed=100):
 assert (a>=4 and a%2==0 or a>=7 and a%2==1) and m>=a and a<=50
 s=a//2;M=m-s+1;odd=a%2;rho=s-1
 # Use t=(1..5) on the five-slice gadget, when necessary.
 five=bool(odd and M%2==0 and a%4==1)
 rng=np.random.default_rng(seed)
 t=np.r_[np.arange(1,6),rng.choice(np.arange(6,51),size=a-5,replace=False)] if five else rng.choice(np.arange(1,51),size=a,replace=False)
 t=t.astype(np.int64);ss=t*t%P if odd else t.copy()
 assert len(set(t))==len(set(ss))==a
 XX=np.eye(a,dtype=np.int64);YY=np.zeros((a,m+2),dtype=np.int64);ZZ=YY.copy()
 YY[:,0]=ZZ[:,0]=1;YY[:,1]=t;ZZ[:,1]=ss
 zex=list(range(3,s+2)) if odd else list(range(2,s+1))
 yex=list(range(s+1,2*s))
 assert len(zex)==len(yex)==rho
 for j,k in enumerate(zex):ZZ[:,2+j]=[pow(int(x),k,P) for x in t]
 for j,k in enumerate(yex):YY[:,2+j]=[pow(int(x),k,P) for x in t]
 if odd:
  ZZ[:,2+rho]=t;YY[:,2+rho]=[pow(int(x),3,P) for x in t]
 X=[];Y=[];Z=[]
 def point(ids,ya,za=None,coefs=None):
  x=np.zeros(a,dtype=np.int64);y=np.zeros(m,dtype=np.int64);z=y.copy()
  x[list(ids)]=1 if coefs is None else coefs
  for j,v in ya:y[j]=v
  for j,v in (ya if za is None else za):z[j]=v
  X.append(x);Y.append(y);Z.append(z)
 if not odd:
  for j in range(rho,m):
   for i in range(0,a,2):point([i,i+1],[(j,1)])
 else:
  coupled=rho
  rest=list(range(rho+1,m))
  last=rest.pop() if len(rest)%2 else None
  for j in range(0,len(rest),2):
   q0,q1=rest[j:j+2]
   for i in range(a):point([i,(i+1)%a],[(q0,1),(q1,i+1)])
  gamma=np.array([pow(int(i),-3,P) for i in t])
  # The finite five-slice control is needed only if a==1 mod4 and M even.
  start=0
  if five:
   assert last is not None and rank(control(t[:5],X5,Y5,Z5))==15
   for x,y,z in zip(X5,Y5,Z5):point(range(5),[(coupled,int(y[0])),(last,int(y[1]))],[(coupled,int(z[0])),(last,int(z[1]))],x)
   start=5
  for i in range(start,a,4):
   ids=list(range(i,min(i+4,a)))
   assert rank(np.stack([np.ones(len(ids),dtype=np.int64),t[ids],gamma[ids],(ss*gamma)[ids]]))==len(ids)
   point(ids,[(coupled,1)])
   if last is not None:
    for j in range(0,len(ids),2):point(ids[j:j+2],[(last,1)])
 r=(a*(2*m-a+2)+3)//4
 assert len(X)==r,(a,m,len(X),r)
 return np.asarray(X),np.asarray(Y),np.asarray(Z),XX,YY,ZZ

def literal(a,m,fac):
 X,Y,Z,XX,YY,ZZ=fac;b=m+2
 rows=[(i,j,k) for i in range(a) for j in range(b) for k in range(b) if j<2 or k<2]
 I,J,K=np.array(rows).T;cols=[]
 for x,y,z in zip(XX,YY,ZZ):
  for i in range(a):cols.append((I==i)*y[J]*z[K])
  for j in range(b):cols.append((J==j)*x[I]*z[K])
  for k in range(b):cols.append((K==k)*x[I]*y[J])
 for x,y,z in zip(X,Y,Z):
  yp=np.r_[np.zeros(2,dtype=np.int64),y];zp=np.r_[np.zeros(2,dtype=np.int64),z]
  for j in range(2):cols.append((J==j)*x[I]*zp[K])
  for k in range(2):cols.append((K==k)*x[I]*yp[J])
 mat=(np.asarray(cols,dtype=np.int64).T%P).astype('<u2').copy(order='C')
 with tempfile.NamedTemporaryFile() as f:
  mat.tofile(f);f.flush();rr=int(subprocess.check_output([str(ROOT/'rank101'),str(mat.shape[0]),str(mat.shape[1]),f.name]))
 assert rr==len(rows),(a,m,rr,len(rows));return rr,mat.shape[1]

def main():
 n=0
 for a in (4,7,8,9,10,11,13,16,19):
  for m in (a,a+1):
   for seed in range(100,120):
    try:fac=construct(a,m,seed);break
    except AssertionError:
     print('SLOPE_RETRY',a,m,seed,flush=True)
   else:raise RuntimeError((a,m))
   rr,nc=literal(a,m,fac);r=fac[0].shape[0]
   print('BORDER',a,m,'r0',r,'rank',rr,'columns',nc,'seed',seed,flush=True);n+=1
 print('ALL_UNIVERSAL_BORDER_CHECKS',n,flush=True)
if __name__=='__main__':main()
