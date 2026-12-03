"""First-order cokernel experiment, including primary dependencies beyond cross tokens."""
from verify import *

def trial(a,b,c,p,seed=0,direct=False):
 h,r,k,d=params(a,b,c);q,B=divmod(k,c);ns=[q+1]*B+[q]*(c-B)
 rng=np.random.default_rng(837*a+191*b+7*c+p+100000*seed);X=rng.integers(1,p,(r,a),dtype=np.int64);Y=rng.integers(1,p,(r,b),dtype=np.int64)
 W=(X[:,:,None]*Y[:,None,:]%p).reshape(r,a*b);Q=null(W,p);K=a*b-r;assert Q.shape==(a*b,K)
 D=[];N=[]
 for x,y in zip(X,Y):
  E=np.vstack([np.kron(np.eye(a,dtype=np.int64),y),np.kron(x,np.eye(b,dtype=np.int64))])@Q%p;Z,piv=rref(E,p);assert len(piv)==h;D.append(Z[:h]);N.append(null(Z[:h],p))
 groups=[];off=0;H=[];P=[];s0=0
 for t,n in enumerate(ns):
  g=list(range(off,off+n));groups.append(g);off+=n
  L=np.vstack([D[j]@N[k+t]%p for j in g]) if n else np.zeros((0,d),dtype=np.int64)
  H.append(N[k+t]@null(L,p)%p);P.append(null(L.T,p).T);s0+=fast_rank(L,p)
  assert H[-1].shape[1]==max(0,d-n*(h-n-1))
 weights=rng.integers(1,p,(k,c),dtype=np.int64)
 blocks=[]
 for s,g in enumerate(groups):
  row=[]
  for t in range(c):
   E=np.vstack([weights[j,t]*(D[j]@H[t]%p)%p for j in g]) if g else np.zeros((0,H[t].shape[1]),dtype=np.int64)
   row.append(P[s]@E%p)
  blocks.append(np.hstack(row))
 M=np.vstack(blocks);rk=fast_rank(M,p);target=sum(z.shape[1] for z in H);extra=sum(max(0,n*(h-n-1)-d) for n in ns)
 print('FIRST_ORDER',a,b,c,p,'primary_surplus',extra,'rank',rk,'target',target,'rows',M.shape[0],flush=True)
 if direct and rk==target:
  G0=np.zeros((k,c),dtype=np.int64)
  for t,g in enumerate(groups):G0[g,t]=1
  ia=np.eye(a,dtype=np.int64);ib=np.eye(b,dtype=np.int64);ic=np.eye(c,dtype=np.int64)
  for eps in range(1,6):
   G=(G0+eps*weights)%p;Z=np.concatenate([-G.T,np.eye(c,dtype=np.int64)],axis=1).T%p;rows=[]
   for x,y,z in zip(X,Y,Z):
    rows.extend(np.kron(np.kron(u,y),z)%p for u in ia);rows.extend(np.kron(np.kron(x,v),z)%p for v in ib);rows.extend(np.kron(np.kron(x,y),t)%p for t in ic)
   dr=fast_rank(rows,p)
   print('FIRST_ORDER_DIRECT',a,b,c,p,'eps',eps,'rank',dr,'target',a*b*c,flush=True)
   if dr==a*b*c:break
  else:raise AssertionError('no finite epsilon in tested range')
 return rk==target
if __name__=='__main__':
 for case in [(7,7,9),(6,10,10),(6,9,13),(7,8,13),(6,10,14),(8,8,14),(6,11,15),(7,10,15),(8,9,15),(6,12,16),(5,14,17),(8,10,16),(5,8,8)]:
  for p in (1009,1013):
   for i in range(3):
    if trial(*case,p,i):break
