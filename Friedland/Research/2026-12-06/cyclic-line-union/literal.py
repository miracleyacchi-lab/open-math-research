"""Independent tangent matrix: actual finite parameters, no grouped elimination."""
import numpy as np
from verify import rank,cases,bound

def trial(n,u,v,q,t,p,rng):
 B=rng.integers(0,p,(q,n,u-q));C=rng.integers(0,p,(q,n,v-q));I=np.eye(n,dtype=np.int64);P=np.roll(I,1,axis=0)
 J=[];Eu=np.eye(u,dtype=np.int64);Ev=np.eye(v,dtype=np.int64);Eq=np.eye(q,dtype=np.int64)
 def add(x,y,z):
  J.extend(np.einsum('si,j,k->sijk',I,y,z).reshape(n,-1)%p)
  J.extend(np.einsum('i,sj,k->sijk',x,Eu,z).reshape(u,-1)%p)
  J.extend(np.einsum('i,j,sk->sijk',x,y,Ev).reshape(v,-1)%p)
 for j in range(q):
  T=(I+2*j*P)%p;assert rank(T,p)==n
  for h in range(n):add(T[:,h],np.r_[Eq[j],B[j,h]],np.r_[Eq[j],C[j,h]])
 for _ in range(t):add(rng.integers(0,p,n),rng.integers(0,p,u),rng.integers(0,p,v))
 R=rank(np.array(J),p);assert R==n*u*v
 print('literal',p,(u,v,n),'r',n*q+t,'rank',R,flush=True)
if __name__=='__main__':
 rng=np.random.default_rng(2026120619)
 cs=sorted((c for c in cases() if c[4]*bound(*c[:4])>=c[0]),key=lambda c:c[0]*c[1]*c[2])[:4]
 for p in (1009,1013):
  for c in cs:trial(*c,p,rng)
