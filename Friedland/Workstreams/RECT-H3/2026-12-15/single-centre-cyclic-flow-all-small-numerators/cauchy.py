import numpy as np
from field import fast_rank,P
def test(q,u,seed):
 rng=np.random.default_rng(seed)
 t=np.arange(1,q+1,dtype=np.int64); beta=np.arange(q+1,2*q+1,dtype=np.int64)
 C=np.array([[pow(int(b-x)%P,-1,P) for b in beta] for x in t],dtype=np.int64)
 U=rng.integers(P,size=(q,u),dtype=np.int64)
 G=rng.integers(P,size=(u,q),dtype=np.int64)
 D=np.einsum('il,kl,is->ikls',C,G,U).reshape(q*u,q*u)%P
 return fast_rank(D),q*u
for q in range(2,25):
 for u in range(1,q):
  r,N=test(q,u,59000+100*q+u)
  if r!=N:print(q,u,r,N,flush=True)
