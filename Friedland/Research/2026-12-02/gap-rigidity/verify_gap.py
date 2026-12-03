import numpy as np
from bundle_basis import rr,rank,null,module,ev

def ivs(p):return np.array([0]+[pow(i,-1,p) for i in range(1,p)],np.int64)
def canon(W,p,iv):
 R,P=rr(W.T,p,iv);return R[:len(P)].T

def jac(U,Z,p):return np.concatenate([np.einsum('ij,k->ikj',u,z).reshape(len(u),-1) for u,z in zip(U,Z)])%p

def gaps(p):
 iv=ivs(p);rng=np.random.default_rng(9173);count=0
 for d,m,r,n0,n1 in [(4,1,7,1,1),(6,2,12,1,1),(7,3,15,2,1),(9,3,18,2,2),(8,4,16,3,1),(5,2,10,2,1),(7,1,12,1,2)]:
  while True:
   G=rng.integers(0,p,(d,d),dtype=np.int64)
   if rank(G,p,iv)==d:break
  U=[]
  for i in range(r):
   while True:
    A=rng.integers(0,p,(m,n0),dtype=np.int64);B=rng.integers(0,p,(d-m,n1),dtype=np.int64)
    if rank(A,p,iv)==n0 and rank(B,p,iv)==n1:break
   N=np.block([[A,rng.integers(0,p,(m,n1),dtype=np.int64)],[np.zeros((d-m,n0),np.int64),B]])
   U.append(null((G@N%p).T,p,iv).T)
  prev={}
  for trial in range(5):
   T=rng.choice(np.arange(p),r,replace=False);P,deg=module(U,T,d,p,iv);ds=sorted(map(int,deg));cuts=[j for j in range(1,d) if ds[j]-ds[j-1]>=2]
   if trial==0:print('GAPS',p,d,m,r,ds,cuts,flush=True)
   for j in cuts:
    idx=np.flatnonzero(deg<=ds[j-1]);t=int(next(t for t in range(p) if t not in T));W=canon(ev(P,t,p)[:,idx],p,iv)
    assert W.shape[1]==j
    for F in P:assert rank(np.column_stack([W,F[:,idx]]),p,iv)==j
    for t in [int(t) for t in range(p) if t not in T][:5]:assert np.array_equal(canon(ev(P,t,p)[:,idx],p,iv),W)
    es=[rank(u@W%p,p,iv) for u in U];assert sum(es)==sum(ds[:j])
    if j in prev:assert np.array_equal(prev[j],W)
    else:prev[j]=W
    c=ds[j-1]+1;Z=rng.integers(0,p,(r,c),dtype=np.int64)
    assert c*j-rank(jac([u@W%p for u in U],Z,p),p,iv)>=c*j-sum(es)>0
    count+=1
 return count

def segre(a,b,r,p,rng,iv):
 X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64);A=np.eye(a,dtype=np.int64);B=np.eye(b,dtype=np.int64)
 V=null(np.einsum('ri,rj->rij',X,Y).reshape(r,a*b),p,iv);d=a*b-r;s=a+b-2
 if V.shape[1]!=d:return None
 U=[]
 for x,y in zip(X,Y):
  R,P=rr(np.concatenate([np.einsum('i,lj->lij',x,B).reshape(b,a*b),np.einsum('li,j->lij',A,y).reshape(a,a*b)])@V%p,p,iv)
  if len(P)!=s:return None
  U.append(R[:s])
 return X,Y,U

def secs(P,deg,k):
 d=P.shape[1];out=[]
 for j,l in enumerate(deg):
  for t in range(k+1-int(l)):
   C=np.zeros((k+1,d),np.int64);C[t:t+int(l)+1]=P[:int(l)+1,:,j];out.append(C)
 return np.array(out,np.int64).reshape(len(out),k+1,d)

def pert(U,T,c,p,iv):
 r=len(T);d=U[0].shape[1];s=len(U[0]);Z=np.array([[pow(int(t),j,p) for j in range(c)] for t in T],np.int64);J=jac(U,Z,p)
 P,deg=module(U,T,d,p,iv);Q,qd=module([null(u,p,iv).T for u in U],T,d,p,iv)
 assert sorted(map(int,qd))==sorted(r-int(l) for l in deg)
 H=secs(P,deg,c-1);L=secs(Q,qd,r-c-1);h=len(H);l=len(L);R=rank(J,p,iv)
 assert h==c*d-R and l==s*r-R
 assert not np.any(J@H.reshape(h,c*d).T%p)
 left=[];values=[]
 for i,t in enumerate(T):
  w=1
  for j,v in enumerate(T):
   if i!=j:w=w*(int(t)-int(v))%p
  q=np.array([ev(q0[:,None,:],int(t),p)[0] for q0 in L],np.int64).reshape(l,d)*iv[w]%p
  aug,_=rr(np.column_stack([U[i].T,q.T]),p,iv);mult=aug[:s,s:].T;assert np.array_equal(mult@U[i]%p,q)
  left.append(mult);values.append(q)
 leftall=np.concatenate(left,axis=1);assert rank(leftall,p,iv)==l and not np.any(leftall@J%p)
 direction=None
 for i in range(r):
  for j in range(c):
   F=values[i]@H[:,j,:].T%p;assert np.array_equal(F,left[i]@U[i]@H[:,j,:].T%p)
   if direction is None and np.any(F):direction=(i,j)
 print('PERT',p,r,d,c,'degrees',sorted(map(int,deg)),'ker/coker',h,l,'direction',direction,flush=True)
 return J,Z,direction,h,l

def literal(X,Y,Z,p,iv):
 a=X.shape[1];b=Y.shape[1];c=Z.shape[1];A=np.eye(a,dtype=np.int64);B=np.eye(b,dtype=np.int64);C=np.eye(c,dtype=np.int64);J=[]
 for x,y,z in zip(X,Y,Z):J.extend([np.einsum('li,j,k->lijk',A,y,z).reshape(a,-1),np.einsum('i,lj,k->lijk',x,B,z).reshape(b,-1),np.einsum('i,j,lk->lijk',x,y,C).reshape(c,-1)])
 return rank(np.concatenate(J)%p,p,iv)

def tests():
 exceptions=repairs=0
 for a,b,c,r,p in [(3,3,3,4,1009),(3,5,5,7,1013),(3,7,7,10,1009)]:
  iv=ivs(p);rng=np.random.default_rng(a*100+b);X,Y,U=segre(a,b,r,p,rng,iv);T=rng.choice(np.arange(p),r,replace=False)
  J,Z,w,h,l=pert(U,T,c,p,iv);assert h==1 and w is None;assert literal(X,Y,Z,p,iv)==a*b*c-1;exceptions+=1
 for a,b,c,r,p in [(4,4,6,8,11),(5,8,9,18,23),(6,6,8,16,17),(6,7,10,20,23)]:
  iv=ivs(p);rng=np.random.default_rng(a*10000+b*100+c);found=False
  for trial in range(1,201):
   data=segre(a,b,r,p,rng,iv)
   if data is None:continue
   X,Y,U=data;T=rng.choice(np.arange(p),r,replace=False);Z=np.array([[pow(int(t),j,p) for j in range(c)] for t in T],np.int64);J=jac(U,Z,p)
   if J.shape[1]-rank(J,p,iv)!=1:continue
   J,Z,w,h,l=pert(U,T,c,p,iv)
   if w is None:continue
   i,j=w;old=literal(X,Y,Z,p,iv);assert old==a*b*c-1
   for v in range(1,p):
    Z2=Z.copy();Z2[i,j]=(Z2[i,j]+v)%p
    if rank(jac(U,Z2,p),p,iv)==J.shape[1]:
     new=literal(X,Y,Z2,p,iv);assert new==a*b*c
     print('REPAIRED',a,b,c,r,p,'trial',trial,'rank',old,new,'direction',w,'epsilon',v,flush=True);repairs+=1;found=True;break
   if found:break
  if not found:print('NOT_FOUND',a,b,c,r,p,flush=True)
 return exceptions,repairs

if __name__=='__main__':
 n=sum(gaps(p) for p in (1009,1013));print('GAP_CHECKS',n,flush=True)
 e,k=tests();print('SUMMARY',n,e,k,flush=True)
