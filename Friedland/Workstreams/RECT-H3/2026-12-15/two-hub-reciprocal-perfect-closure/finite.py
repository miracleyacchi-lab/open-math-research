"""All block types of finite exceptional perfect-budget ray shapes.
Exact GF(1009) ranks of normalized genuine tangent rows. No literal abc matrix.
"""
from pathlib import Path
import sys
from field import kernel,rank_reduce,P,fast_rank
from gates import data
import numpy as np
def mm(A,B):
 # all entries reduced; summation bound inner dimension * (P-1)^2 < 2^53.
 assert A.shape[-1]*(P-1)**2 < 2**53
 return (A.astype(float)@B.astype(float)).astype(np.int64)%P
def blocktypes(n,k,c):
 a=2*n+1;Q=c//(k+1)
 M=[Q+(k-1)*((n*Q+a-1-h)//a) for h in range(a)]
 out=set()
 for l in range(Q):
  J={((l*n)+j)%a for j in range(n)}
  out.add(tuple(sorted(M[h] for h in J)+sorted(M[h] for h in range(a) if h not in J)))
 return sorted(out)
def ranktest(a,b,k,M,seed):
 n=2;v=k+1
 K=[b-x for x in M];E=sum(K)
 T=[k]*n+[1]*(n+1)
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

def failures():
 for v in (range(3,4) if "--only3" in sys.argv else range(4,15)):
  for j in range(1,11):
   t=v*j-3;z=data(2,v-1,t)
   if z and not all(z[-1]):yield v,t,z
def run():
 total=0
 for v,t,z in failures():
  a,b,c,R,E,Y,d,delta,mm0,mx,K,Kmax,gates=z
  for i,M in enumerate(blocktypes(2,v-1,c)):
   for trial in range(3):
    seed=57000000+10000*v+100*t+10*i+trial
    res=ranktest(a,b,v-1,M,seed)
    if res:
     assert sum(res)==E*v
     print('PASS',a,b,c,'v,t',v,t,'M',M,'seed',seed,'B,ord,deriv',res,'total',E*v,flush=True);total+=1;break
   else:print('FAIL',a,b,c,'M',M,flush=True);raise SystemExit(1)
 print('PASS all finite shapes block types',total,flush=True)
if __name__=='__main__':run()
