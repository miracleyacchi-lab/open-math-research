from pathlib import Path
from hashlib import sha256
import numpy as np, json, sys, time
P=Path('h3-publish-1445/CoordinateCandidate')
D=Path(__file__).resolve().parent
p=1009
pins={'BAND':'818247ae39623db5ccd19bcae0eea89db02f68d39104bcd451c330580cdc58cd',
'D8':'4b9a56f970f9107ad605e79feab3933048bd2b1b6452368afbda6bc62503d839'}
def rref(M,dim):
 A=M.copy()%p; js=[]
 for c in range(dim):
  k=len(js)
  if k>=len(A):break
  ts=np.flatnonzero(A[k:,c])
  if not len(ts):continue
  t=k+ts[0]; A[[k,t]]=A[[t,k]]
  A[k,c:]=A[k,c:]*pow(int(A[k,c]),-1,p)%p
  q=A[:,c].copy();q[k]=0
  A[:,c:]=(A[:,c:]-q[:,None]*A[k,c:])%p
  js.append(c)
 return A,js
def reduce(H,L):
 nd,nt=L.shape; e,g=H.shape[1:]; eye=np.eye(g,dtype=np.int64)
 assert np.array_equal(L[:,:nd],np.eye(nd,dtype=np.int64))
 picks=np.array([[np.flatnonzero(np.all(H[d]==x,axis=-1))[0] for x in eye] for d in range(nd)])
 rest=np.array([np.setdiff1d(np.arange(e),r) for r in picks])
 assert all(len(r)==len(np.unique(np.r_[r,s]))-len(s) for r,s in zip(rest,picks))
 full=np.concatenate([np.einsum('d,eg->deg',L[:,t],H[t]).reshape(nd*e,g) for t in range(nt)],axis=1)%p
 M=np.concatenate([np.concatenate([L[d,t]*(H[t,rest[d]]-H[d,rest[d]]@H[t,picks[d]]) for t in range(nd,nt)],axis=1) for d in range(nd)],axis=0)%p
 rowP=np.concatenate([i*e+picks[i] for i in range(nd)])
 rowR=np.concatenate([i*e+rest[i] for i in range(nd)])
 A,B=full[rowP,:nd*g],full[rowP,nd*g:]
 C,Dd=full[rowR,:nd*g],full[rowR,nd*g:]
 assert np.array_equal(A,np.eye(nd*g,dtype=np.int64)) and np.array_equal((Dd-C@B)%p,M)
 detRows=rref(M.T,M.shape[0])[1]
 r=len(detRows)
 if r!=M.shape[1]: raise ValueError((M.shape,r))
 n=M.shape[1]; RR,pr=rref(np.c_[M[detRows],np.eye(n,dtype=np.int64)],n)
 assert np.array_equal(RR[:,:n],np.eye(n,dtype=np.int64))
 I=np.zeros((n,len(M)),dtype=np.int64);I[:,detRows]=RR[:,n:]
 assert np.array_equal(I@M%p,np.eye(n,dtype=np.int64))
 return picks,rest,M,I
for name in ('BAND','D8'):
 fn=P/(name+'-coordinate-seed1.npz')
 assert sha256(fn.read_bytes()).hexdigest()==pins[name]
 data=np.load(fn)
 modes=[(name+'-large',data['local_H'],data['L'])]
 if name=='D8':modes.append((name+'-small',data['local_H'][data['small_mark_positions']],data['L2']))
 for key,H,L in modes:
  t=time.monotonic(); picks,rest,M,I=reduce(H,L)
  out=D/(key+'-donor-eliminated.npz')
  np.savez_compressed(out,picks=picks,rest=rest,M=M,I=I)
  print(json.dumps(dict(key=key, shape=M.shape, rank=M.shape[1], digits=int(M.max()), generation_seconds=time.monotonic()-t, sha256=sha256(out.read_bytes()).hexdigest())))
