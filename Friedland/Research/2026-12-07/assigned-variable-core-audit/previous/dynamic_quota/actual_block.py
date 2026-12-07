"""Prior exact strip solver with optional fixed actual slopes."""
import numpy as np
from verify import inv,randmat

def block(d,h,K,B,p,rng,used,lam,keep,marked,amp=None,fixed_tau=None):
 s=d+1;Q=len(keep)
 if amp is None:amp=np.ones((s,K),np.int64)
 for tries in range(30):
  pairs=[randmat(rng,B,p) for _ in range(2*s)]
  P=np.array([a for a,b in pairs[:s]]);Pi=np.array([b for a,b in pairs[:s]])
  Z=np.array([a for a,b in pairs[s:]]);Zi=np.array([b for a,b in pairs[s:]])
  U=rng.integers(p,size=(s,B,h),dtype=np.int64);V=rng.integers(p,size=(s,B,h),dtype=np.int64)
  tau=np.array([rng.choice(np.array([x for x in range(p) if x not in used[i]]),B,replace=False) for i in range(s)]) if fixed_tau is None else fixed_tau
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
