import numpy as np
from field import fast_rank,kernel,P
from itertools import combinations
def rank(a,n,v,u,S,g0,seed,typ="random"):
 q=v-u;ts=[q]*n+[u]*(n+1)+[0]*(a-2*n-1)
 S=tuple(S);H=[h for h in range(a) if h not in S];target=list(S)+[g0]
 rng=np.random.default_rng(seed)
 Z=[rng.integers(P,size=(t,v),dtype=np.int64) for t in ts]
 Q=[kernel(z) for z in Z]
 M={h:(q if h==g0 else v) for h in H}
 # g0 radial subspace is first q coords. others full group.
 Y={h:(np.eye(v,dtype=np.int64)[:,:q] if h==g0 else rng.integers(P,size=(v,v),dtype=np.int64)) for h in H}
 for h in H:
  if typ=="coordinate":Y[h]=np.eye(v,dtype=np.int64)[:,:M[h]]
 V={h:rng.integers(P,size=(M[h],a),dtype=np.int64) for h in H}
 C={h:rng.integers(P,size=(ts[h],a),dtype=np.int64) for h in H}
 out=[]
 for h in H:
  for i in range(ts[h]):
   blocks=[]
   for g in target:
    k=u if g==g0 else v
    if g==h:blocks.append(np.zeros((M[h],k*(v-ts[g])),dtype=np.int64));continue
    py=Y[h][-k:,:].T
    pz=Z[h][i:i+1]@Q[g]%P
    x=np.einsum("jk,l->jkl",py,pz.ravel()).reshape(M[h],-1)%P
    x=x*(V[h][:,g]-C[h][i,g])[:,None]%P
    blocks.append(x)
   out.append(np.concatenate(blocks,axis=1))
 D=np.concatenate(out,axis=0)
 assert D.shape[0]==D.shape[1],D.shape
 return fast_rank(D),len(D)
if __name__=="__main__":
 for a,n,v,u in [(5,2,5,2),(5,2,7,2),(5,2,11,2),(6,2,5,2),(7,3,7,2),(9,2,11,2)]:
  for S in combinations(range(a),n):
   for g in range(a):
    if g in S:continue
    if tuple(sorted(S,key=lambda h:(h>=n,h>=2*n+1,h)))!=S:continue
    # count types, choose canonical by type
    tt=lambda h:0 if h<n else (1 if h<2*n+1 else 2)
    counts=tuple(sum(tt(h)==j for h in S) for j in range(3));key=(counts,tt(g))
    if "seen" not in locals():seen={}
    k=(a,n,v,u,key)
    if k in seen:continue
    seen[k]=1;r,N=rank(a,n,v,u,S,g,59001)
    print(a,n,v,u,key,r,N,N-r,flush=True)
