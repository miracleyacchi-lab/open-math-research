import numpy as np
from check import rref,rank,null,row

def local(a,X,Y,W,T,XM,ZM):
 s=T.shape[1];Z=np.concatenate([T,W],axis=1);EA=np.eye(a,dtype=np.int64);E2=np.eye(2,dtype=np.int64);EC=np.eye(s+2,dtype=np.int64)
 L=[]
 for x,y,z in zip(X,Y,Z):
  L.extend(row(u,y,z) for u in EA);L.extend(row(x,v,z) for v in E2);L.extend(row(x,y,w) for w in EC)
 for x,z in zip(XM,ZM):L.extend(row(x,v,np.r_[z,[0,0]]) for v in E2)
 return np.stack(L)
def cross(X,Y,V,W):
 E2=np.eye(2,dtype=np.int64);L=[row(x,y,w) for x,y in zip(X,Y) for w in E2];L.extend(row(v,y,w) for v,w in zip(V,W) for y in E2);return np.stack(L)
def make(a,s,n,p):
 h=(a*(s-a+2)+3)//4;d=a*(s-a+2)-2*h
 rng=np.random.default_rng(20261209+10000*a+100*s+n)
 nodes=np.arange(1,a*n+1).reshape(n,a)
 X=np.array([[[pow(int(t),j,p) for j in range(a)] for t in ns] for ns in nodes],dtype=np.int64)
 W=np.stack([np.ones_like(nodes),nodes],axis=-1)
 Y=np.stack([np.ones(a,dtype=np.int64),np.arange(1,a+1)**2],axis=-1)
 V=rng.integers(0,101,(n,a,a),dtype=np.int64);T=rng.integers(0,101,(n,a,s),dtype=np.int64)
 XM=rng.integers(0,101,(h,a),dtype=np.int64);ZM=rng.integers(0,101,(h,s),dtype=np.int64);YM=rng.integers(0,101,(h,n,2),dtype=np.int64)
 return h,d,X,Y,W,V,T,XM,ZM,YM

def check(a,s,n,p):
 h,d,X,Y,W,V,T,XM,ZM,YM=make(a,s,n,p);m=a-2
 Fs=[]
 for i in range(n):
  F=null(local(a,X[i],Y,W[i],T[i],XM,ZM),p);Fs.append(F)
  if F.shape[1]!=d:return ('local',i,F.shape[1],d)
 R=np.zeros((2*h*n,n*d),dtype=np.int64);outs=[[] for i in range(n)];ins=[[] for i in range(n)]
 for i in range(n):
  F=Fs[i].reshape(a,2,s+2,d)
  for j in range(n):
   if i==j:continue
   H=cross(X[i],Y,X[j],W[j]);Hd=cross(V[i],Y,V[j],W[j]);N=null(H,p);L=null(H.T,p)
   if N.shape[1]!=m:return ('cross',i,j,N.shape[1])
   D=L.T@Hd@N%p
   if rank(D,p)!=m:return ('derivative',i,j,rank(D,p))
   Dinv=rref(np.concatenate([D,np.eye(m,dtype=np.int64)],axis=1),p)[0][:,m:]
   Bs=np.stack([row(x,y,t) for x,t in zip(X[j],T[j]) for y in np.eye(2,dtype=np.int64)])
   B=np.concatenate([np.zeros((2*a,d),dtype=np.int64),-Bs@F[:,:,:s,:].reshape(2*a*s,d)])%p
   O=L.T@B%p
   E=np.einsum('hi,hj,ijkm->hkm',XM,YM[:,i],N.reshape(a,2,2,m)).reshape(2*h,m)%p
   R[2*h*j:2*h*(j+1),d*i:d*(i+1)]=E@Dinv@O%p
   outs[i].append(O);ins[j].append(E)
 result=rank(R,p);o=[rank(np.concatenate(x,axis=0),p) for x in outs];e=[rank(np.concatenate(x,axis=1),p) for x in ins]
 return result,n*d,min(o),min(e)
if __name__=='__main__':
 for a in range(3,9):
  for s in range(a-1,a+4):
   h=(a*(s-a+2)+3)//4;d=a*(s-a+2)-2*h
   n=max(2,(d+a-3)//(a-2)+1)
   for k in range(n,n+2):print(a,s,k,h,d,[(p,check(a,s,k,p)) for p in (1009,1013)],flush=True)
