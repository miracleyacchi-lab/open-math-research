"""Rank of actual normalized multi-high block."""
from homogeneous import mm
from field import kernel,fast_rank,P
import numpy as np
def ranktest(v,u,b,M,seed):
 a=5;K=[b-x for x in M];E=sum(K)
 T=[v-u]*2+[u]*3
 if any(m<s or m>b for m,s in zip(M,T)):return
 rng=np.random.default_rng(seed)
 Y=[rng.integers(P,size=(b,m),dtype=np.int64) for m in M]
 V=[rng.integers(P,size=(m,a),dtype=np.int64) for m in M]
 Z=[rng.integers(P,size=(s,v),dtype=np.int64) for s in T]
 Pj=[kernel(y.T).T for y in Y]
 Q=[kernel(z) for z in Z]
 if any(p.shape!=(kk,b) for p,kk in zip(Pj,K)) or any(q.shape!=(v,v-s) for q,s in zip(Q,T)):return
 py=[[mm(pg,y) for y in Y] for pg in Pj]
 zz=[[mm(z,q) for z in Z] for q in Q]
 O=[];ordrank=0
 for g in range(a):
  rows=[np.outer(py[g][h][:,i],zz[g][h][i]).ravel()%P for h in range(a) if g!=h for i in range(T[h])]
  U=kernel(np.array(rows,dtype=np.int64));O.append(U)
  rr=K[g]*(v-T[g])-U.shape[1]
  if rr!=len(rows):return
  ordrank+=rr
 # Residual derivatives: genuine difference (v_hj-v_hi)*P_g y_hj*Z_i in each receiver.
 D=[]
 for h in range(a):
  for i in range(T[h]):
   mask=np.arange(M[h])!=i
   parts=[]
   for g in range(a):
    if g==h:
     parts.append(np.zeros((M[h]-1,O[g].shape[1]),dtype=np.int64));continue
    p=py[g][h][:,mask].T
    z=zz[g][h][i]
    x=np.einsum('jk,l->jkl',p,z).reshape(M[h]-1,-1)%P
    x=mm(x,O[g])
    x=x*(V[h][mask,g]-V[h][i,g])[:,None]%P
    parts.append(x)
   D.append(np.concatenate(parts,axis=1))
 D=np.concatenate(D,axis=0)
 if D.shape[0]!=D.shape[1]:raise AssertionError(D.shape)
 rr=fast_rank(D)
 if rr!=len(D):return
 return sum(K[g]*T[g] for g in range(a)),ordrank,rr

