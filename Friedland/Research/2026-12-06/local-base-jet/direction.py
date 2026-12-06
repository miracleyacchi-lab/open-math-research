"""Direction-only polynomial criterion; no target coefficients or tangent-kernel search."""
import numpy as np
from verify import pencils
from jet import rank,solve

def certificate(L,x,y,i,j,p,rng):
 n,_,u,v=L.shape;S=u+v-2;fx=np.arange(u)!=j;fy=np.arange(v)!=j
 M=L[:,:,fx,:][:,:,:,fy];g=np.concatenate(((L@y)[:,:,fx],(x@L)[:,:,fy]),axis=2)%p
 assert not np.any(g[i]);assert not np.any(np.einsum('i,hkij,j->hk',x,L,y)%p)
 for _ in range(4):
  z=rng.integers(0,p,S);a,b=z[:u-1],z[u-1:];s=g@z%p
  if any(not np.any(s[h]) for h in range(n) if h!=i):continue
  coeff=np.column_stack((s[:,1],-s[:,0]))%p
  G=np.delete(np.einsum('hk,hkd->hd',coeff,g)%p,i,axis=0)
  if rank(G,p)!=n-1:continue
  assert not np.any(G@z%p)
  Q=np.einsum('i,hkij,j->hk',a,M,b)%p
  H=np.delete(np.einsum('hk,hk->h',coeff,Q)%p,i)
  A=Q[i];pol=np.concatenate((M[i]@b,a@M[i]),axis=1)%p
  ell=(A[0]*pol[1]-A[1]*pol[0])%p
  assert int(ell@z)%p==0
  Aug=np.vstack((np.column_stack((G,H)),np.r_[ell,0]))%p
  if rank(Aug,p)!=n:continue
  w=solve(G,-H,p);assert w is not None
  if not int(ell@w)%p:
   from verify import null
   K=null(G,p);choices=K[(K@ell)%p!=0];assert len(choices);w=(w+choices[0])%p
  assert int(ell@w)%p and not np.any((G@w+H)%p)
  return True
 return False

def main():
 rng=np.random.default_rng(2026120616)
 for p in (1009,1013):
  for u,v,n,q in [(3,3,3,1),(3,4,5,1),(6,9,13,2),(5,14,17,2),(8,19,25,3),(7,32,37,3),(10,33,41,4),(13,18,29,4),(5,8,8,2),(5,12,14,2),(6,8,11,2),(9,30,30,4),(12,26,26,5),(18,19,33,5)]:
   U=u-q;V=v-q;B=rng.integers(0,p,(q,n,U));C=rng.integers(0,p,(q,n,V));L=pencils(B,C,p);count=0
   # all marked rows for group zero and all groups at row zero
   pairs=[(0,i) for i in range(n)]+[(j,0) for j in range(1,q)]
   for j,i in pairs:
    x=np.r_[np.eye(q,dtype=np.int64)[j],B[j,i]];y=np.r_[np.eye(q,dtype=np.int64)[j],C[j,i]]
    count+=certificate(L,x,y,i,j,p,rng)
   print('direction',p,(u,v,n),'q',q,'certified',count,'of',len(pairs),flush=True)
if __name__=='__main__':main()
