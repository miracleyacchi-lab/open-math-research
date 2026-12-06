"""Local 2/3-jet certificates; exact GF arithmetic. Independent generic point rank check."""
import numpy as np
from verify import null,pencils

def solve(A,b,p):
 A=np.array(A,dtype=np.int64)%p;b=np.array(b,dtype=np.int64).reshape(-1,1)%p
 m,n=A.shape;E=np.hstack((A,b));P=[];k=0
 for j in range(n):
  if k==m:break
  ids=np.flatnonzero(E[k:,j])
  if not len(ids):continue
  i=k+int(ids[0]);E[[i,k]]=E[[k,i]];E[k]=E[k]*pow(int(E[k,j]),-1,p)%p
  col=E[:,j].copy();col[k]=0;E=(E-col[:,None]*E[k])%p;P.append(j);k+=1
 if np.any(E[k:,-1]):return None
 w=np.zeros(n,dtype=np.int64);w[P]=E[:k,-1];return w

def rank(A,p):return A.shape[1]-len(null(A,p))

def test(u,v,n,q,p,rng):
 U=u-q;V=v-q;S=u+v-2;assert u*v==q*(n+S)+2 and n<=S
 B=rng.integers(0,p,(q,n,U));C=rng.integers(0,p,(q,n,V));L=pencils(B,C,p)
 # direct independent generic full-mark projective differential rank
 xg=rng.integers(0,p,u);yg=rng.integers(0,p,v)
 e=np.einsum('i,hkij,j->hk',xg,L,yg)%p
 grad=np.concatenate((L@yg,xg@L),axis=2)%p
 D=(e[:,0,None]*grad[:,1]-e[:,1,None]*grad[:,0])%p
 actual=rank(D,p)
 # one base point, vary targets. Rank n-1 => smooth local fiber of other pencils.
 j=i=0;x=np.r_[np.eye(q,dtype=np.int64)[j],B[j,i]];y=np.r_[np.eye(q,dtype=np.int64)[j],C[j,i]]
 fx=np.arange(u)!=j;fy=np.arange(v)!=j;M=L[:,:,fx,:][:,:,:,fy]
 grads=np.concatenate(((L@y)[:,:,fx],(x@L)[:,:,fy]),axis=2)%p
 assert not np.any(grads[i]);assert not np.any(np.einsum('i,hkij,j->hk',x,L,y)%p)
 best=0;cert='none';attempts=0
 for attempt in range(4):
  coeff=rng.integers(0,p,(n,2));H=np.einsum('hk,hkij->hij',coeff,M)%p
  G=np.einsum('hk,hkd->hd',coeff,grads)%p;G=np.delete(G,i,axis=0)
  K=null(G,p);attempts+=1
  if len(K)!=S-n+1:continue
  # nonzero alternative member's differential on tangent for at least one direction per row
  # ensures the chosen targets are realized away from the base on the local fiber.
  if any(not np.any(grads[h]@K.T%p) for h in range(1,n)):continue
  # Exact restriction of own two quadratics; compare coefficients on tangent basis.
  left=K[:,:u-1];right=K[:,u-1:]
  Q=left@M[i]@right.T%p
  Qs=(Q+Q.transpose(0,2,1))%p
  if rank(Qs.reshape(2,-1),p)==2:
   cert='quadratic';best=2;break
  for s in range(8):
   k=rng.integers(0,p,len(K))@K%p;a,b=k[:u-1],k[u-1:]
   if any(not np.any(grads[h]@k%p) for h in range(1,n)):continue
   A=np.einsum('i,kij,j->k',a,M[i],b)%p
   rhs=-np.delete(np.einsum('i,hij,j->h',a,H,b)%p,i,axis=0)
   w=solve(G,rhs,p);assert w is not None and np.array_equal(G@w%p,rhs%p)
   c,d=w[:u-1],w[u-1:]
   Z=(np.einsum('i,kij,j->k',c,M[i],b)+np.einsum('i,kij,j->k',a,M[i],d))%p
   if int(A[0]*Z[1]-A[1]*Z[0])%p:
    cert='cubic';best=3;break
  if best:break
 if best: assert actual==n, (u,v,n,q,p,actual,cert) # independent check; random rank failure possible, not logical implication mod p sample
 print('CASE',p,(u,v,n),q,'slack',S-n,'jet',cert,'attempts',attempts,'generic_rank',actual,flush=True)
 return cert,actual==n


if __name__=='__main__':
 from collections import Counter
 rng=np.random.default_rng(2026120614)
 cases=[(3,3,3,1),(3,4,5,1),(6,9,13,2),(5,14,17,2),(8,19,25,3),(7,32,37,3),(10,33,41,4),(13,18,29,4)]
 extra=[]
 for q in range(2,6):
  for u in range(2*q+1,4*q):
   for v in range(u,min(40,2*q+(4*q*(q-1)+2)//(u-2*q))+1):
    if (u*v-2)%q:continue
    n=(u*v-2)//q-u-v+2
    if v<=n<u+v-2 and n<50:extra.append((u,v,n,q))
 cases+= [extra[i] for i in np.linspace(0,len(extra)-1,18,dtype=int)]
 for p in (1009,1013):
  C=Counter();full=0
  for case in cases:
   cert,ok=test(*case,p,rng);C[cert]+=1;full+=ok
  print('TOTAL',p,len(cases),dict(C),'generic_full',full,flush=True)
