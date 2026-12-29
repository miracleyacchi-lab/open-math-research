#!/usr/bin/env python3
"""Finite lower/upper seeds for six-factor gap-2 family (2^4,n,n+2)."""
import itertools,sys,json,numpy as np,time
p=101
def require(b,msg):
 if not b:raise ValueError(msg)
def dims(n):return [2,2,2,2,n,n+2]
def shape(n):
 D=2*n+5;N=16*n*(n+2);m=N//D
 return N,D,m,(N+D-1)//D
def matrix(n,P):
 ds=dims(n);N,D,m,r=shape(n)
 require(len(P)==r,"physical owner count")
 X=np.array(list(itertools.product(*(range(d) for d in ds))),dtype=np.int64)
 A=np.empty((N,r*D),dtype=np.int16)
 for j,point in enumerate(P):
  require([len(y) for y in point]==ds and all(y[0]==1 and all(type(v)==int and 0<v<p for v in y) for y in point),"bad physical factor")
  f=np.stack([np.array(y)[X[:,i]] for i,y in enumerate(point)],axis=1)
  w=np.ones(N,dtype=np.int64)
  for i in range(len(ds)):w=w*f[:,i]%p
  col=[w]
  for i,d in enumerate(ds):
   y=np.ones(N,dtype=np.int64)
   for h in range(len(ds)):
    if h!=i:y=y*f[:,h]%p
   col.extend(y*(X[:,i]==k) for k in range(1,d))
  A[:,j*D:(j+1)*D]=np.stack(col,axis=1).astype(np.int16)
 return A
def discover(A):
 X=A.copy();rr=list(range(len(X)));cc=[];pp=[];r=0
 for j in range(X.shape[1]):
  idx=np.flatnonzero(X[r:,j])
  if not len(idx):continue
  z=r+int(idx[0]);X[[r,z]]=X[[z,r]];rr[r],rr[z]=rr[z],rr[r]
  u=int(X[r,j]);pp.append(u);cc.append(j)
  X[r,j:]=(X[r,j:]*pow(u,-1,p))%p
  X[r+1:,j:]=(X[r+1:,j:]-X[r+1:,j,None]*X[r,j:])%p
  r+=1
  if r==len(X):break
 return rr[:r],cc,pp
def replay(A,pp,block=48):
 # Independent fixed order integer blocked elimination.
 B=A.copy().astype(np.int16);d=[1];n=len(B)
 require(B.shape==(n,n) and len(pp)==n,"bad minor")
 for start in range(0,n,block):
  end=min(n,start+block)
  for j in range(start,end):
   u=int(B[j,j]);require(0<u<p and u==pp[j],"fixed pivot failure")
   d.append(d[-1]*u%p)
   B[j,j:]=(B[j,j:]*pow(u,-1,p))%p
   v=B[j+1:end,j:];f=v[:,0,None].copy()
   v[:]=(v-f*B[j,j:])%p
  if end==n:break
  panel=B[end:,start:end].copy()
  L=np.empty(panel.shape,dtype=np.int32)
  for j in range(end-start):
   f=panel[:,j].copy();L[:,j]=f
   v=panel[:,j+1:]
   v[:]=(v-f[:,None]*B[start+j,start+j+1:end])%p
  delta=L@B[start:end,end:].astype(np.int32)
  B[end:,end:]=(B[end:,end:]-delta)%p
 return d
def verify(C):
 n=C["n"];N,D,m,r=shape(n);P=C["points"];rr,cc,pp=C["rows"],C["cols"],C["pivots"]
 require(2<=n<=8 and len(rr)==len(cc)==len(pp)==N and len(set(rr))==len(set(cc))==N
  and all(0<=v<N for v in rr) and all(0<=v<r*D for v in cc) and cc[:D*m]==list(range(D*m)),"bad fixed chart")
 A=matrix(n,P);d=replay(A[np.ix_(rr,cc)],pp)
 require(d[D*m]==C["floorDet"] and d[N]==C["ceilDet"] and d[D*m] and d[N],"wrong residues")
 print("PASS n",n,"floor",m,"rank",D*m,"det",d[D*m],"ceil",r,"rank",N,"det",d[N],"mod101")
def generate():
 rng=np.random.default_rng(444402)
 for n in range(2,9):
  t0=time.monotonic();N,D,m,r=shape(n)
  P=[[[1]+rng.integers(1,p,d-1).tolist() for d in dims(n)] for j in range(r)]
  A=matrix(n,P);rr,cc,pp=discover(A)
  require(len(rr)==N and cc[:m*D]==list(range(m*D)),"rank failure")
  d=[1]
  for u in pp:d.append(d[-1]*u%p)
  C={"n":n,"points":P,"rows":rr,"cols":cc,"pivots":pp,"floorDet":d[m*D],"ceilDet":d[N]}
  # data JSON one line, log to stderr
  print(json.dumps(C,separators=(",",":")),flush=True)
  print("generation n",n,"seconds",time.monotonic()-t0,file=sys.stderr,flush=True)
if __name__=="__main__":
 if len(sys.argv)>=2:
  for f in sys.argv[1:]:
   with open(f,encoding="utf-8") as g:verify(json.load(g))
 else:generate()
