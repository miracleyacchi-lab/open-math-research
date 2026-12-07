"""Exact finite-field checks of the smaller-core rectangular strip system."""
import numpy as np
from scan import plan,parameters,expected

def rr(A,p,stop=None):
 A=np.array(A,dtype=np.int64,copy=True)%p;h,w=A.shape;row=0;ps=[]
 for j in range(w if stop is None else stop):
  if row==h:break
  nz=np.flatnonzero(A[row:,j])
  if not len(nz):continue
  k=row+int(nz[0]);A[[row,k]]=A[[k,row]];A[row]=A[row]*pow(int(A[row,j]),-1,p)%p
  z=A[:,j].copy();z[row]=0;A=(A-z[:,None]*A[row])%p;ps.append(j);row+=1
 return A,ps

def rank(A,p):return len(rr(A,p)[1])
def inv(A,p):
 n=len(A);Z,ps=rr(np.concatenate([A,np.eye(n,dtype=np.int64)],axis=1),p,n)
 return Z[:,n:] if len(ps)==n else None

def null(A,p,n):
 R,ps=rr(A.reshape(-1,n),p);free=[i for i in range(n) if i not in set(ps)]
 N=np.zeros((n,len(free)),np.int64);N[free,np.arange(len(free))]=1;N[ps,:]=-R[:len(ps),free]%p
 assert not np.any(A@N%p);return N

def randmat(rng,B,p):
 while True:
  A=rng.integers(p,size=(B,B),dtype=np.int64);Q=inv(A,p)
  if Q is not None:return A,Q

def marks(h,K):
 cells=[(j,j) for j in range(h)]+[(i,j) for i in range(h) for j in range(h) if i!=j]
 return cells[:K]

def block(d,h,K,B,p,rng,used,lam,keep,marked,amp=None):
 s=d+1;Q=len(keep)
 if amp is None:amp=np.ones((s,K),np.int64)
 for tries in range(30):
  pairs=[randmat(rng,B,p) for _ in range(2*s)]
  P=np.array([a for a,b in pairs[:s]]);Pi=np.array([b for a,b in pairs[:s]])
  Z=np.array([a for a,b in pairs[s:]]);Zi=np.array([b for a,b in pairs[s:]])
  U=rng.integers(p,size=(s,B,h),dtype=np.int64);V=rng.integers(p,size=(s,B,h),dtype=np.int64)
  tau=np.array([rng.choice(np.array([x for x in range(p) if x not in used[i]]),B,replace=False) for i in range(s)])
  pure=[];mixed=[];good=True
  for i in range(s):
   A=np.zeros((2*d*B,2*h*B),np.int64);D=np.zeros((2*d*B,2*Q),np.int64);row=0
   for j in range(s):
    if i==j:continue
    a0=Pi[i]@P[j]%p;b0=Zi[i]@Z[j]%p
    for t in range(B):
     a=a0[:,t];b=b0[:,t];u=(U[j,t]-a@U[i])%p;v=(V[j,t]-b@V[i])%p;ev=np.outer(u,v).reshape(-1)[keep]%p
     A[row,:h*B]=((-a*tau[i])[:,None]*v).ravel()%p;A[row,h*B:]=((-b*tau[i])[:,None]*u).ravel()%p
     A[row+1,:h*B]=(a[:,None]*v).ravel()%p;A[row+1,h*B:]=(b[:,None]*u).ravel()%p
     D[row,:Q]=-ev;D[row+1,Q:]=-ev;row+=2
   C=inv(A[:2*h*B],p)
   if C is None:good=False;break
   sol=C@D[:2*h*B]%p;assert not np.any((A[:2*h*B]@sol-D[:2*h*B])%p)
   pure.append((A[2*h*B:]@sol-D[2*h*B:])%p)
   phi=sol[:h*B].reshape(B,h,2*Q);psi=sol[h*B:].reshape(B,h,2*Q)
   M=np.zeros((2*K*B,2*Q),np.int64)
   for l,(u,v) in enumerate(marked):
    for t in range(B):
     a=Pi[i,:,t];b=Zi[i,:,t]
     rowv=np.einsum('t,tn->n',(a*(lam[i,l]-tau[i]))%p,phi[:,v,:])%p
     colv=np.einsum('t,tn->n',(b*(lam[i,l]-tau[i]))%p,psi[:,u,:])%p
     E=np.eye(h,dtype=np.int64)
     er=np.outer(a@U[i]%p,E[:,v]).ravel()[keep];ec=np.outer(E[:,u],b@V[i]%p).ravel()[keep]
     rowv[:Q]-=er;rowv[Q:]-=lam[i,l]*er;colv[:Q]-=ec;colv[Q:]-=lam[i,l]*ec
     M[l*B+t]=amp[i,l]*rowv%p;M[(K+l)*B+t]=amp[i,l]*colv%p
   mixed.append(M)
  if good:
   for i in range(s):used[i].update(tau[i].tolist())
   return pure,mixed,tries
 raise AssertionError(('strip square rank',d,h,K,B,p))

def audit(d,m,p):
 s,r,h,K,W,e=parameters(d,m);z=plan(d,m);assert z is not None
 h,K,W,e,Q,c,b,bs=z;marked=marks(h,K);keep=np.array([i*h+j for i in range(h) for j in range(h) if (i,j) not in marked])
 assert len(keep)==Q; rng=np.random.default_rng(123457+d*1000+m+p)
 # Split large filler blocks into widths two or three. Targets retained.
 widths=[]
 for B,target in bs:
  if target is not None or B<=3:widths.append(B)
  else:widths += [2]*((B-3)//2)+[3] if B%2 else [2]*(B//2)
 assert sum(widths)==W
 for trial in range(5):
  lam=rng.integers(2,p,size=(s,K),dtype=np.int64);used=[set() for _ in range(s)];pr=[[] for _ in range(s)];mi=[[] for _ in range(s)];retries=0
  for B in widths:
   P,M,n=block(d,h,K,B,p,rng,used,lam,keep,marked);retries+=n
   for i in range(s):pr[i].append(P[i]);mi[i].append(M[i])
  kernels=[null(np.concatenate(pr[i]),p,2*Q) for i in range(s)];dims=[N.shape[1] for N in kernels]
  J=np.concatenate([np.concatenate(mi[i])@kernels[i]%p for i in range(s)],axis=1)
  headrank=rank(J,p);need=sum(dims);pure_lower=2*max(0,Q-e*W)
  assert all(k==pure_lower for k in dims), (dims,pure_lower)
  print('ACTUAL',p,'a,m,r',2*s,m,r,'h,K,e',h,K,e,'pure_remaining',need,'head_rows',len(J),'rank',headrank,'retries',retries,'trial',trial,flush=True)
  if headrank==need:return
 raise AssertionError('mixed head rank')

def local(d,h,K,B,p,rng):
 # At a collision the selected scalar evaluates actual independent tail pairs.
 # Compatibility plus vanishing mixed strips equals the two projected-basis
 # annihilator systems (all d external labels).  Compute them literally.
 marked=marks(h,K);keep=np.array([i*h+j for i in range(h) for j in range(h) if (i,j) not in marked],dtype=np.int64);Q=len(keep);k=min(K,h);need=min(Q,B*min(d,2*(d-h+k)))
 if Q==0:return 0
 for retry in range(30):
  rows=[]
  for t in range(B):
   U=rng.integers(p,size=(d,h),dtype=np.int64);V=rng.integers(p,size=(d,h),dtype=np.int64)
   if rank(U.T,p)!=h or rank(V.T,p)!=h:break
   ev=np.array([np.outer(u,v).ravel()[keep] for u,v in zip(U,V)])
   NV=null(V[:,k:].T,p,d);NU=null(U[:,k:].T,p,d)
   rows.extend([NV.T@ev%p,NU.T@ev%p])
  else:
   if rank(np.concatenate(rows),p)==need:return retry
 raise AssertionError(('leading scalar rank',d,h,K,B,p))

if __name__=='__main__':
 for p in (1009,1013):
  rng=np.random.default_rng(p);total=retries=0
  for d in range(4,11):
   for h in range(2,d+1):
    for K in sorted(set([1,min(h,2),h,min(h*h,d+1)])):
     for B in (2,3):
      retries+=local(d,h,K,B,p,rng);total+=1
  print('LOCAL_RECTANGULAR',p,total,'retries',retries,flush=True)
  for d,m in [(7,38),(8,43),(8,46),(8,52),(9,57),(14,82)]:audit(d,m,p)
 print('ALL_REDUCED_CORE_PASS',flush=True)
