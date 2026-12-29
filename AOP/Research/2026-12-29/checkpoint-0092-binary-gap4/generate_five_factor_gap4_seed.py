#!/usr/bin/env python3
import itertools,numpy as np,json
p=101
def mat(d,pts):
 X=np.array(list(itertools.product(*(range(x) for x in d))),dtype=np.int64)
 cols=[]
 for P in pts:
  f=np.stack([np.array(v)[X[:,i]] for i,v in enumerate(P)],axis=1)
  cols.append(np.prod(f,axis=1)%p)
  for i,m in enumerate(d):
   for j in range(1,m):
    g=f.copy();g[:,i]=(X[:,i]==j);cols.append(np.prod(g,axis=1)%p)
 return np.stack(cols,axis=1)
def gauss(A):
 X=A.copy().astype(np.int64)%p; r=0; rs=list(range(len(X))); cs=[];det=1
 for j in range(X.shape[1]):
  ids=np.flatnonzero(X[r:,j])
  if not len(ids):continue
  i=r+int(ids[0]);X[[i,r]]=X[[r,i]];rs[i],rs[r]=rs[r],rs[i]
  w=int(X[r,j]);det=det*w%p
  X[r]=X[r]*pow(w,-1,p)%p
  X[r+1:]=(X[r+1:]-X[r+1:,j:j+1]*X[r])%p
  cs.append(j);r+=1
  if r==len(X):break
 return rs[:r],cs,det
def verify(d,points):
 A=mat(d,points);r,c,det=gauss(A)
 return len(r),det
def gen(a):
 d=[2,2,2,a,a+4];N=int(np.prod(d));D=sum(d)-len(d)+1
 r=(N+D-1)//D
 f=N//D
 for trial in range(5):
  rg=np.random.default_rng(56123+100*a+trial)
  P=[[[1]+rg.integers(0,p,m-1).tolist() for m in d] for i in range(r)]
  rf,df=verify(d,P[:f]);ru,du=verify(d,P)
  if rf==f*D and ru==N:
   print(json.dumps(dict(a=a,dimensions=d,points=P,floor=f,ceil=r,lr=rf,ld=df,ur=ru,ud=du),separators=(",",":")));return
 print("FAIL",a,rf,ru)

def mixgen(a,alpha):
 d=[2,2,2,a,a+4];N=int(np.prod(d));D=sum(d)-len(d)+1;r=4*a+1
 X=np.array(list(itertools.product(*(range(x) for x in d))),dtype=np.int64)
 for trial in range(5):
  rg=np.random.default_rng(56140+100*a+trial)
  pts=[[[1]+rg.integers(0,p,m-1).tolist() for m in d] for i in range(r)]
  parts=[[[1]+rg.integers(0,p,m-1).tolist() if j!=3 else [0]*m for j,m in enumerate(d)] for i in range(alpha)]
  C=[]
  for Q in parts:
   f=np.stack([np.array(v)[X[:,i]] for i,v in enumerate(Q)],axis=1)
   for j in range(a):
    g=f.copy();g[:,3]=(X[:,3]==j);C.append(np.prod(g,axis=1)%p)
  A=np.concatenate([mat(d,pts),np.stack(C,axis=1)],axis=1)
  r0,c0,dt=gauss(A)
  if len(r0)==r*D+alpha*a:
   print(json.dumps(dict(a=a,alpha=alpha,dimensions=d,fullPoints=pts,aFiberMarks=[Q[:3]+Q[4:] for Q in parts],rank=len(r0),det=dt),separators=(",",":")));return
 print("FAIL MIX",a,alpha,len(r0))

if __name__=="__main__":
 mixgen(2,2)
 mixgen(3,3)
 for a in range(1,12):gen(a)
