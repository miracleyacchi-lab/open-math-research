#!/usr/bin/env python3
import itertools,numpy as np,json,math
p=101
def req(c,m):
 if not c:raise ValueError(m)
def matrix(d,pts):
 X=np.array(list(itertools.product(*(range(x) for x in d))),dtype=np.int64);cols=[]
 for P in pts:
  f=np.stack([np.array(v)[X[:,i]] for i,v in enumerate(P)],axis=1)
  cols.append(np.prod(f,axis=1)%p)
  for i,m in enumerate(d):
   for j in range(1,m):
    g=f.copy();g[:,i]=(X[:,i]==j);cols.append(np.prod(g,axis=1)%p)
 return np.stack(cols,axis=1)
def gauss(A):
 X=A.copy().astype(np.int64)%p; r=0;rs=list(range(len(X)));cs=[];det=1
 for j in range(X.shape[1]):
  ids=np.flatnonzero(X[r:,j])
  if not len(ids):continue
  i=r+int(ids[0]);X[[i,r]]=X[[r,i]];rs[i],rs[r]=rs[r],rs[i]
  w=int(X[r,j]);det=det*w%p;X[r]=X[r]*pow(w,-1,p)%p
  X[r+1:]=(X[r+1:]-X[r+1:,j:j+1]*X[r])%p
  cs.append(j);r+=1
  if r==len(X):break
 return rs[:r],cs,det
def rankdet(A):
 rs,cs,d=gauss(A);return len(rs),d
def vec(vs):return np.array([math.prod(vs[i][x] for i,x in enumerate(X))%p for X in itertools.product(*(range(len(v)) for v in vs))],dtype=np.int64)
def fiber(w):return np.stack([vec(w+[[1,0]]),vec(w+[[0,1]])],axis=1)
def tiny():
 for tr in range(10):
  rg=np.random.default_rng(73175+tr)
  P=[[[1,int(rg.integers(0,p))] for j in range(3)] for i in range(5)]
  ww=[[[1,int(rg.integers(0,p))] for j in range(2)] for i in range(3)]
  M=np.stack([vec(v) for v in P],axis=1)
  cert=[rankdet(np.concatenate([matrix([2,2,2],[P[i]]),M[:,[j for j in range(5) if j!=i]]],axis=1)) for i in range(5)]
  if any(r!=8 for r,d in cert):continue
  F1,F2,Fx=map(fiber,ww)
  C1=np.concatenate([M,F1],axis=1);C2=np.concatenate([M,F2],axis=1)
  # In two empty B slices, individual spans dim7 and one A-fiber across both supplies two independent residual directions.
  A=np.block([[C1,np.zeros_like(C1),Fx],[np.zeros_like(C2),C2,Fx]])
  mcert=rankdet(A)
  if mcert[0]==16:
   print(json.dumps(dict(case="k2tiny",fullYMarks=P,WMarks=ww,activeCerts=cert,twoEmptyCert=mcert),separators=(",",":")));return
 raise ValueError("tiny")
def fullbase(k,b):
 d=[2]*k+[b];r=2**(k-1)+1
 for tr in range(5):
  rg=np.random.default_rng(73300+100*k+b+tr)
  P=[[[1]+rg.integers(0,p,m-1).tolist() for m in d] for i in range(r)]
  rr,dt=rankdet(matrix(d,P))
  if rr==r*(k+b):
   print(json.dumps(dict(case="purebase",k=k,b=b,points=P,rank=rr,det=dt),separators=(",",":")));return
 raise ValueError("purebase")
def mixedbase(k,n,delt,alpha):
 d=[2]*k+[n,n+delt];q=2**(k-1);r=q*n+1;D=2*n+delt+k-1
 X=np.array(list(itertools.product(*(range(x) for x in d))),dtype=np.int64)
 for tr in range(5):
  rg=np.random.default_rng(73500+100*delt+n+tr)
  P=[[[1]+rg.integers(0,p,m-1).tolist() for m in d] for i in range(r)]
  parts=[[[1]+rg.integers(0,p,m-1).tolist() for m in d[:k]+[d[-1]]] for i in range(alpha)]
  C=[]
  for Q in parts:
   f=np.stack([np.array(v)[X[:,i]] for i,v in enumerate(Q[:k])]+[np.array(Q[-1])[X[:,-1]]],axis=1)
   for j in range(n):C.append(np.prod(f,axis=1)*(X[:,k]==j)%p)
  A=np.concatenate([matrix(d,P),np.stack(C,axis=1)],axis=1)
  rr,dt=rankdet(A)
  if rr==r*D+alpha*n:
   print(json.dumps(dict(case="mixedbase",k=k,n=n,delta=delt,alpha=alpha,fullPoints=P,aFiberMarks=parts,rank=rr,det=dt),separators=(",",":")));return
 raise ValueError("mixedbase")

def gen_nonbinary():
 W=[2,3,3,3];Q=math.prod(W)//2;w=sum(x-1 for x in W)
 for b,rnk in [(w,Q),(w+1,Q+1)]:
  d=W+[b];r=rnk;D=w+b;N=math.prod(d)
  for trial in range(3):
   rg=np.random.default_rng(75000+b+trial)
   P=[[[1]+rg.integers(0,p,m-1).tolist() for m in d] for i in range(r)]
   rr,dt=rankdet(matrix(d,P))
   if rr==r*D:
    print(json.dumps(dict(case="pure",W=W,b=b,r=r,points=P,rank=rr,det=dt),separators=(",",":")));break
  else:print("FAIL",b,rr)
 # n=2, delta=w, lower/upper mixed base for g=1.
 n=2;delta=w;b=n+delta;d=W+[n,b];r=Q*n+1;D=n+b+w-1
 for alpha in [12,13]:
  X=np.array(list(itertools.product(*(range(x) for x in d))),dtype=np.int64)
  for trial in range(3):
   rg=np.random.default_rng(75100+alpha+trial)
   P=[[[1]+rg.integers(0,p,m-1).tolist() for m in d] for i in range(r)]
   parts=[[[1]+rg.integers(0,p,m-1).tolist() for m in W+[b]] for i in range(alpha)]
   C=[]
   for Qp in parts:
    f=np.stack([np.array(v)[X[:,i]] for i,v in enumerate(Qp[:-1])]+[np.array(Qp[-1])[X[:,-1]]],axis=1)
    for j in range(n): C.append(np.prod(f,axis=1)*(X[:,-2]==j)%p)
   A=np.concatenate([matrix(d,P),np.stack(C,axis=1)],axis=1);rr,dt=rankdet(A)
   if rr==r*D+alpha*n:
    print(json.dumps(dict(case="mixed",W=W,n=n,delta=delta,r=r,alpha=alpha,fullPoints=P,aFiberMarks=parts,rank=rr,det=dt),separators=(",",":")));break
  else:print("FAIL mixed",alpha,rr)
if __name__=="__main__":gen_nonbinary()
