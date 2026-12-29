#!/usr/bin/env python3
"""Exact GF101 blocked LU discovery. Float-free fixed replay is separate."""
import numpy as np,itertools,json,time,sys,base64
p=101
def require(b,msg):
 if not b:raise ValueError(msg)
def cfg(n,gap):
 D=2*n+gap+3; N=16*n*(n+gap); return [2,2,2,2,n,n+gap],N,D,N//D,(N+D-1)//D
def mat(n,gap,P):
 ds,N,D,m,r=cfg(n,gap)
 require(len(P)==r,"owner count")
 X=np.array(list(itertools.product(*(range(d) for d in ds))),dtype=np.int32)
 A=np.empty((N,D*r),dtype=np.int16)
 for j,point in enumerate(P):
  require([len(y) for y in point]==ds and all(y[0]==1 and all(0<v<p for v in y) for y in point),"coordinate")
  f=np.stack([np.array(y,dtype=np.int64)[X[:,i]] for i,y in enumerate(point)],axis=1)
  col=[np.prod(f,axis=1)%p]
  for i,d in enumerate(ds):
   w=np.prod(np.delete(f,i,axis=1),axis=1)%p
   col.extend(w*(X[:,i]==k) for k in range(1,d))
  A[:,j*D:(j+1)*D]=np.stack(col,axis=1).astype(np.int16)
 return A
def replay(A,pp,block=64):
 B=A.copy().astype(np.int16);n=len(B);d=[1]
 require(B.shape==(n,n) and len(pp)==n,"square")
 for start in range(0,n,block):
  end=min(n,start+block)
  for j in range(start,end):
   u=int(B[j,j]);require(0<u<p and u==pp[j],"pivot")
   d.append(d[-1]*u%p)
   B[j,j:]=(B[j,j:]*pow(u,-1,p))%p
   v=B[j+1:end,j:];coef=v[:,0,None].copy()
   v[:]=(v-coef*B[j,j:])%p
  if end==n:break
  panel=B[end:,start:end].copy();L=np.empty(panel.shape,dtype=np.int32)
  for j in range(end-start):
   coef=panel[:,j].copy();L[:,j]=coef
   v=panel[:,j+1:];v[:]=(v-coef[:,None]*B[start+j,start+j+1:end])%p
  delta=L@B[start:end,end:].astype(np.int32)
  B[end:,end:]=(B[end:,end:]-delta)%p
 return d
def encode16(A):return base64.b64encode(np.asarray(A,dtype="<u2").tobytes()).decode("ascii")
def decode16(s):return np.frombuffer(base64.b64decode(s,validate=True),dtype="<u2").tolist()
def encode8(A):return base64.b64encode(np.asarray(A,dtype="u1").tobytes()).decode("ascii")
def decode8(s):return np.frombuffer(base64.b64decode(s,validate=True),dtype="u1").tolist()
def packpoints(P):return encode8([x for Y in P for z in Y for x in z])
def unpackpoints(C):
 ds,N,D,m,r=cfg(C["n"],C["gap"]);arr=decode8(C["physicalU8"])
 require(len(arr)==r*sum(ds),"literal factor input")
 J=0;out=[]
 for j in range(r):
  X=[]
  for d in ds:X.append(arr[J:J+d]);J+=d
  out.append(X)
 return out
def verify(C):
 ds,N,D,m,r=cfg(C["n"],C["gap"]);P=unpackpoints(C)
 rr,pp=decode16(C["rowsLE16"]),decode8(C["pivotsU8"])
 require(len(rr)==len(pp)==N and sorted(rr)==list(range(N)),"chart")
 A=mat(C["n"],C["gap"],P);t=time.monotonic()
 cols=decode16(C["columnsLE16"]) if "columnsLE16" in C else list(range(N))
 require(len(cols)==len(set(cols))==N and cols[:m*D]==list(range(m*D)) and all(0<=j<r*D for j in cols),"literal column chart")
 d=replay(A[np.ix_(rr,cols)],pp)
 require(d[m*D]==C["floorDet"] and d[N]==C["ceilDet"] and d[N] and d[m*D],"det")
 print("PASS",C["n"],C["gap"],"floor",m,"rank",m*D,"det",d[m*D],"ceil",r,"rank",N,"det",d[N],"mod101 replay seconds",time.monotonic()-t,flush=True)


if __name__=="__main__":
    for path in sys.argv[1:]:
        with open(path,encoding="utf-8") as f:verify(json.load(f))
