"""Exact block Schur rank: BLAS products on small blocks are exact binary64 integers (<2^53)."""
import json,sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base/'../h3_g49'))
import poolcheck as L
np=L.np;P=L.P;rank_reduce=L.rank_reduce;inv=L.inv
def fast_rank(A,bs=64):
 A=np.asarray(A,dtype=np.int64)%P;total=0
 while A.shape[0] and A.shape[1]:
  b=min(bs,A.shape[1]);X=A[:,:b].copy();order=np.arange(len(A));r=0;cols=[]
  for j in range(b):
   ids=np.flatnonzero(X[r:,j])
   if not len(ids):continue
   i=r+int(ids[0]);X[[r,i]]=X[[i,r]];order[[r,i]]=order[[i,r]]
   X[r,j:]=X[r,j:]*pow(int(X[r,j]),-1,P)%P
   X[r+1:,j:]=(X[r+1:,j:]-X[r+1:,j,None]*X[r,None,j:])%P
   r+=1;cols.append(j)
   if r==len(A):break
  total+=r
  if not r:A=A[:,b:];continue
  if r==len(A) or b==A.shape[1]:break
  a=A[order[:r]][:,cols];c=A[order[r:]][:,cols]
  coef=(c.astype(float)@inv(a).astype(float)).astype(np.int64)%P
  right=A[order[:r],b:];base0=A[order[r:],b:]
  # coefficient sums <=64*(1008)^2, exact in binary64 including each product.
  A=(base0-(coef.astype(float)@right.astype(float)).astype(np.int64))%P
 return total
def verify(w):
 a,b,c=w['shape'];R=(a*b*c+a+b+c-3)//(a+b+c-2);O=w['owners'];assert len(O)==R
 radial=np.array([np.outer(x,y).ravel() for x,y,z in O])%P
 r,M,piv=rank_reduce(radial,True);assert r==R
 free=sorted(set(range(a*b))-set(piv));E=len(free)
 N=np.zeros((a*b,E),dtype=np.int64);N[free,np.arange(E)]=1;N[piv,:]=-M[:r,free]%P
 assert not (radial@N%P).any();N=N.reshape(a,b,E)
 rows=[]
 for x,y,z in O:
  left=np.einsum('j,ije->ie',y,N)%P;right=np.einsum('i,ije->je',x,N)%P
  rows.extend(np.einsum('ie,k->iek',left,z).reshape(a,E*c)%P)
  rows.extend(np.einsum('je,k->jek',right,z).reshape(b,E*c)%P)
 r2=fast_rank(rows)
 print((a,b,c),'radial',r,'quotient',r2,'total',r*c+r2,'required',a*b*c,flush=True)
 assert r2==E*c
if __name__=='__main__':
 rng=np.random.default_rng(5070)
 for a,b in [(80,80),(100,65),(65,100),(75,150),(150,75)]:
  x=rng.integers(0,P,(a,25),dtype=np.int64)@rng.integers(0,P,(25,b),dtype=np.int64)%P
  assert fast_rank(x)==rank_reduce(x)[0]==25
  x=rng.integers(0,P,(a,b),dtype=np.int64);assert fast_rank(x)==rank_reduce(x)[0]
 print('block regression PASS',flush=True)
 for w in json.loads((base/'literal.json').read_text()):verify(w)
 print('PASS',flush=True)
