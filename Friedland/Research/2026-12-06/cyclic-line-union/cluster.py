"""Explicit interval construction, genuine single cycle; both common limit and finite parameters."""
import numpy as np
from verify import null,rank,bound,blocks,cases

def trial(n,u,v,q,t,p,rng):
 U,V=u-q,v-q;m=bound(n,u,v,q);k=m+1
 assert m>=2 and k<=n
 A,B=u-2*q,v-2*q;C=A+B;ell=C-k+2
 opts=[(a,ell-a) for a in range(1,A+1) if 1<=ell-a<=B]
 a,b=max(opts,key=lambda z:min(q,z[0]-1)+min(q,z[1]-1));sb=A-a;sc=B-b
 assert sb+sc==k-2
 # W0 supported on P_B x P_C, S_B x P_C, P_B x S_C
 mask=np.zeros((U,V),bool);mask[:q+sb,:q]=1;mask[:q,:q+sc]=1
 H=rng.integers(0,p,(2,U,V));H[:,mask]=0
 assert rank(H.reshape(2,-1),p)==2
 W=[np.eye(U*V,dtype=np.int64)[i] for i in np.flatnonzero(mask.ravel())]
 probes=[];needed=q*(n-k)+t-1
 for _ in range(100*max(1,needed)):
  if len(probes)==needed:break
  y=rng.integers(0,p,U);K=null((y@H)%p,p)
  z=rng.integers(0,p,len(K))@K%p;w=np.outer(y,z).ravel()%p
  if rank(np.array(W+[w]),p)>len(W):W.append(w);probes.append((y,z))
 assert len(probes)==needed and len(W)==U*V-2
 assert not np.any(np.array(W)@H.reshape(2,-1).T%p)
 # all mark vectors full; inactive t-1 marks pure residual probes
 Y=rng.integers(0,p,(t,u));Z=rng.integers(0,p,(t,v));Y[1:,:q]=0;Z[1:,:q]=0
 for j,(y,z) in enumerate(probes[q*(n-k):],1):Y[j,q:]=y;Z[j,q:]=z
 # actual internal patterns + perturbation, outside product probes
 Bs=np.zeros((q,n,U),np.int64);Cs=np.zeros((q,n,V),np.int64);Bw=np.zeros_like(Bs);Cw=np.zeros_like(Cs)
 for j in range(q):
  Bs[j,:k,j]=rng.choice(np.arange(1,p),size=k,replace=False);Cs[j,:k,j]=rng.choice(np.arange(1,p),size=k,replace=False)
  Bw[j,:k,q:q+sb]=rng.integers(0,p,(k,sb));Cw[j,:k,q:q+sc]=rng.integers(0,p,(k,sc))
  for h in range(k,n):Bs[j,h],Cs[j,h]=probes[j*(n-k)+h-k]
 # verify normalized first-order directions span all k-2 slots independently for retained rows
 for h in range(1,k):
  i=h-1
  for j in range(q):
   G=[]
   for l in range(k):
    if l in (h,i):continue
    row=[]
    for P,D,size in [(Bs,Bw,sb),(Cs,Cw,sc)]:
     row.extend(((D[j,l,q:q+size]-D[j,h,q:q+size])*pow(int((P[j,l,j]-P[j,h,j])%p),-1,p)-(D[j,i,q:q+size]-D[j,h,q:q+size])*pow(int((P[j,i,j]-P[j,h,j])%p),-1,p))%p)
    G.append(row)
   assert rank(G,p)==k-2
 # exact common pencil before active radial, derive true full-factor gradients at internal patterns
 E=[]
 for h in range(1,k):
  PB=np.hstack((-Bs[:,h].T,np.eye(U,dtype=np.int64)));PC=np.hstack((-Cs[:,h].T,np.eye(V,dtype=np.int64)))
  HH=PB.T@H@PC%p;val=(Y[0]@HH@Z[0])%p;assert np.any(val)
  F=(val[1]*HH[0]-val[0]*HH[1])%p
  E.append(np.r_[F@Z[0],Y[0]@F]%p)
 assert rank(E,p)==m
 # literal finite parameters in grouped quotient (not a full tangent matrix).
 BB=Bs.copy();CC=Cs.copy();BB[:,:k]=(BB[:,:k]+3*Bw[:,:k])%p;CC[:,:k]=(CC[:,:k]+3*Cw[:,:k])%p
 BB[:,k:]=BB[:,k:]*17%p;CC[:,k:]=CC[:,k:]*17%p
 # only retained rows need rank; full blocks may fail at boundary because outside probes specialized
 for h in range(1,k):
  i=h-1
  cols=[np.outer(BB[j,l]-BB[j,h],CC[j,l]-CC[j,h]).ravel() for j in range(q) for l in range(n) if l!=h]
  cols += [np.outer(BB[l,i]-BB[l,h],CC[j,i]-CC[j,h]).ravel() for j in range(q) for l in range(q) if j!=l]
  PB=np.hstack((-BB[:,h].T,np.eye(U,dtype=np.int64)));PC=np.hstack((-CC[:,h].T,np.eye(V,dtype=np.int64)))
  cols += [np.outer(y,z).ravel() for y,z in zip(Y@PB.T%p,Z@PC.T%p)]
  K=null(cols,p);assert len(K)==1
  F=PB.T@K[0].reshape(U,V)@PC%p
  E[h-1]=np.r_[F@Z[0],Y[0]@F]%p
 assert rank(E,p)==m
 return m

if __name__=='__main__':
 rng=np.random.default_rng(2026120618)
 cs=[c for c in cases() if c[0]<=20 and bound(*c[:4])>=2 and c[4]*bound(*c[:4])>=c[0]][:8]
 for p in (1009,1013):
  for c in cs:
   for retry in range(6):
    try:m=trial(*c,p,rng);break
    except AssertionError:
     print('retry',p,c,retry,flush=True)
   else:raise RuntimeError(c)
   print('interval',p,c,'m',m,'limit and finite normalized rank PASS',flush=True)
  print('TOTAL',p,len(cs),'PASS',flush=True)
