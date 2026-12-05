"""Exact checks of uniform grouped-basis commutator routing; no genericity inference from failed trials."""
import numpy as np
from itertools import product
from verify import rank, inv, jac

def check(n,u,v,q,t,p,rng):
 B,C=u-q,v-q;D=B*C;I=np.eye(n,dtype=np.int64);P=np.roll(I,1,axis=0)
 U=rng.integers(0,p,(q,n,B));V=rng.integers(0,p,(q,n,C));Y=rng.integers(0,p,(t,B));Z=rng.integers(0,p,(t,C));bound=min(D,q*(n+q-2)+t)
 # In a fixed row h, internal products, all off-diagonal mixed products from
 # the unique predecessor i, and t fresh radial products.
 ranks=[]
 for h in range(n):
  i=(h-1)%n
  cols=[np.outer(U[j,k]-U[j,h],V[j,k]-V[j,h]).ravel() for j in range(q) for k in range(n) if k!=h]
  cols += [np.outer(U[k,i]-U[k,h],V[j,i]-V[j,h]).ravel()*(j-k) for j in range(q) for k in range(q) if j!=k]
  cols += [np.outer(y,z).ravel() for y,z in zip(Y,Z)]
  ranks.append(rank(np.asarray(cols),p))
 assert max(ranks)<=bound
 # literal points in the same deformation, x_j=(I+eta*j*P)e_i
 # and additional residual points. Check enough nonzero eta values for a witness.
 best=0;goal=n*(u*v-D+min(ranks))
 for eta in (1,2,3,4,5):
  X=[];Ys=[];Zs=[]
  for j in range(q):
   T=(I+eta*j*P)%p
   if rank(T,p)<n:break
   for i in range(n):
    X.append(T[:,i]);Ys.append(np.r_[np.eye(q,dtype=np.int64)[j],U[j,i]]);Zs.append(np.r_[np.eye(q,dtype=np.int64)[j],V[j,i]])
  if len(X)!=n*q:continue
  for y,z in zip(Y,Z):
   X.append(rng.integers(0,p,n));Ys.append(np.r_[np.zeros(q,dtype=np.int64),y]);Zs.append(np.r_[np.zeros(q,dtype=np.int64),z])
  best=max(best,rank(jac(np.array(X),np.array(Ys),np.array(Zs),p),p))
  if best>=goal:break
 return min(ranks),bound,best,goal,n*u*v

def main():
 rng=np.random.default_rng(6120612)
 # t=0 (including subabundant and superabundant), t>0 radial extension;
 # critical largest-axis examples with nontrivial remainder.
 cases=[(5,5,5,2,0),(8,8,8,3,0),(6,6,6,2,0),(9,7,6,3,0),(7,8,9,3,0),(5,10,11,5,0),(4,4,4,2,0),(5,8,9,2,1),(9,5,8,2,0),(6,5,5,1,5),(7,5,6,2,0),(8,5,7,2,0),(9,5,8,2,0),(10,5,9,2,1),(8,7,7,2,4),(17,5,9,1,10)]
 full=0
 for p in (1009,1013):
  for n,u,v,q,t in cases:
   assert 2*q<=min(u,v) and 0<=t<n
   L,M,R,G,N=check(n,u,v,q,t,p,rng);full+=R==N
   print('route',n,u,v,q,t,p,'min_row',L,'predicted',M,'literal',R,'jet_bound',G,'N',N,flush=True)
   assert L==M and R>=G
 print('completed',2*len(cases),'literal full',full)
 # Exhaustive arithmetic of the sufficient criterion on a named finite box.
 cnt=eligible=divisible=0;bad=[]
 for a in range(3,19):
  for b in range(a,26):
   for c in range(b,min(60,(a-1)*(b-1))+1):
    if a==3 and b==c and b%2:continue
    s=a+b+c-2;r=(a*b*c+s-1)//s; q,t=divmod(r,c)
    assert 1<=q and 2*q<=a
    cnt+=1;divisible+=t==0;ok=(a-q)*(b-q)<=q*(c+q-2)+t
    if ok:eligible+=1
    else:
     if len(bad)<5:bad.append((a,b,c,r,q,t,(a-q)*(b-q)-q*(c+q-2)-t))
    if t==0:assert ok
 print('critical arithmetic',cnt,'criterion',eligible,'largest-axis divisible',divisible,'uncovered examples',bad)
if __name__=='__main__':main()
