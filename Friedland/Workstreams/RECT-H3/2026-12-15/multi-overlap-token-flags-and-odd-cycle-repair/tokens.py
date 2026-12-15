"""Fixed quotient donor pool with different common functionals per source."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g51'),str(base/'../h3_g49'),str(base/'../h3_g41'),str(base/'../h3_g39')]
import cyclic_pool as C
L=C.L;np=L.np;P=L.P;rank=L.rank;kernel=L.kernel
from collections import Counter
from merge import rk
def token_sets(N,H,F,color):
 G=[set() for _ in range(N)]
 for h in H:
  for j in F[h]:G[j].add(color[h])
 return G
def gate(B,Ks,g,H,F,color):
 G=token_sets(len(Ks),H,F,color)
 if any(len(x)>k for x,k in zip(G,Ks)):return False
 def rr(J):
  return min(B,sum(Ks[j]-len(G[j]) for j in J)+len(set.union(set(),*(G[j] for j in J))))
 for h in H:
  J={h}|set(F[h]);f=sum(Ks[j]-1 for j in F[h]);M=B-Ks[h];d=M-f-1;K=Ks[g]
  if color[h] in G[h] or color[h] in G[g] or d<1 or M<=K:return False
  if rr(J)!=Ks[h]+f+1:return False
  if rr({h,g})!=Ks[h]+K:return False
  if rr(J|{g})-rr(J)!=min(K,d):return False
 return True
def test(k,seed):
 # The full receiver graph component includes donor 1 itself, but each
 # donor has its own common functional. Three distinct tokens.
 B=3*k+1;N=7;H=[0,1,5];g=6;Ks=[k]*N;M=B-k
 F={0:{1,2},1:{3,4},5:{2,3}};color={h:h for h in H}
 assert gate(B,Ks,g,H,F,color)
 G=token_sets(N,H,F,color)
 d=2;cap=M*(d+1);la,r=divmod(cap,k);assert r==3 and k>3
 tdim=(3*r+k-1)//k;ell=3*la+tdim
 rng=np.random.default_rng(seed)
 for tr in range(20):
  tok={h:rng.integers(0,P,B,dtype=np.int64) for h in H}
  Ps=[]
  for j in range(N):
   Ps.append(np.vstack([tok[h] for h in sorted(G[j])]+list(rng.integers(0,P,(k-len(G[j]),B),dtype=np.int64))))
  if any(rank(x)!=k for x in Ps):continue
  Pg=Ps[g];out=[];cursor=0
  for ih,h in enumerate(H):
   Ph=Ps[h];U=kernel(Ph);Y0=U@rng.integers(0,P,(M,M),dtype=np.int64)%P
   gamma=tok[h]@Y0%P
   if rank(Y0)!=M or not min(gamma):break
   Y0=Y0*np.array([pow(int(x),P-2,P) for x in gamma])[None,:]%P
   FF=[]
   for j in sorted(F[h]):
    order=sorted(G[j]);ix=order.index(h);a=Ps[j];FF.append(a[[ix]+[q for q in range(k) if q!=ix]])
   Q=[p@Y0%P for p in FF];assert all(np.all(q[0]==1) for q in Q)
   W=kernel(np.vstack(Q));Y=Pg@Y0%P
   if W.shape[1]!=d or rank(Y@W%P)!=d:break
   t=np.arange(1,M+1);v=rng.integers(0,P,M,dtype=np.int64)
   def rows(Y,Q):return L.raw(np.vstack((Y,np.zeros((1+2*(k-1),M),dtype=np.int64))),t,v,Q)
   R0=rows(Y,Q)
   if R0 is None:break
   Z=rng.integers(0,P,(M,la+1),dtype=np.int64);Ap=L.matrix(R0,Z[:,:la])
   if rk(Ap)!=k*la or rk(L.matrix(R0,Z))!=cap:break
   R=C.extend(np.zeros((k,0),dtype=np.int64),(kernel(Ap.T).T@L.matrix(R0,Z[:,[-1]])%P).T);D=Y@W%P
   coords=[(cursor+j)%k for j in range(r)];cursor+=r;T=np.eye(k,dtype=np.int64)[:,coords]
   if C.inter(D,R).shape[1]!=max(0,d+r-k) or C.inter(D,T).shape[1]!=max(0,d+r-k):break
   rot=C.rotate(D,R,T);B0=C.lift(Y,W,rot);YY=Y0@B0%P
   assert rank(YY)==M and not np.any(Ph@YY%P)
   Q2=[p@YY%P for p in FF];Y2=Pg@YY%P
   assert all(not np.any(q@W%P) and np.all(q[0]==1) for q in Q2)
   RR=rows(Y2,Q2);assert RR is not None
   A2=L.matrix(RR,Z[:,:la]);assert rk(A2)==k*la
   residue=kernel(A2.T).T@L.matrix(RR,Z[:,[-1]])%P
   assert rank(residue)==r and rank(np.column_stack((T,residue.T)))==r
   Z2=np.zeros((M,ell),dtype=np.int64);Z2[:,ih*la:(ih+1)*la]=Z[:,:la]
   Z2[:,3*la:]=Z[:,[-1]]*np.array([pow(ih+1,j,P) for j in range(tdim)])[None,:]%P
   out.append(L.matrix(RR,Z2))
  else:
   x=rk(np.vstack(out));assert x==min(3*cap,k*ell)
   return B,M,k,ell,x,tr
 raise AssertionError(k)
if __name__=='__main__':
 for k in range(4,13):print(test(k,52900+k),flush=True)
 print('PASS 9',flush=True)
