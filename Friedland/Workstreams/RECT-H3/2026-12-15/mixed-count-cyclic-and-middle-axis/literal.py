# Radial quotient exact modular row elimination on eight small example witnesses.
import numpy as np
from pathlib import Path
import json
P=1009
def rank_reduce(mat,full=False):
 A=np.array(mat,dtype=np.int64,copy=True)%P
 row=0;piv=[]
 for j in range(A.shape[1]):
  loc=np.flatnonzero(A[row:,j])
  if not len(loc):continue
  i=row+int(loc[0]);A[[row,i]]=A[[i,row]]
  A[row,j:]=A[row,j:]*pow(int(A[row,j]),-1,P)%P
  if row+1<len(A):A[row+1:,j:]=(A[row+1:,j:]-A[row+1:,j,None]*A[row,None,j:])%P
  piv.append(j);row+=1
  if row==len(A):break
 if full:
  for i,j in reversed(list(enumerate(piv))):
   A[:i,j:]=(A[:i,j:]-A[:i,j,None]*A[i,None,j:])%P
 return row,A,piv

def verify(f):
 a,b,c=f['shape'];R=(a*b*c+a+b+c-3)//(a+b+c-2)
 O=f['owners'];assert len(O)==R
 assert all([len(x),len(y),len(z)]==[a,b,c] and min(x+y+z)>=0 and max(x+y+z)<P for x,y,z in O)
 rad=np.array([np.outer(x,y).ravel() for x,y,z in O])%P
 r,A,piv=rank_reduce(rad,True);assert r==R
 free=sorted(set(range(a*b))-set(piv));E=len(free)
 N=np.zeros((a*b,E),dtype=np.int64);N[free,np.arange(E)]=1;N[piv,:]=-A[:r,free]%P
 assert not (rad@N%P).any();N=N.reshape(a,b,E)
 rows=[]
 for x,y,z in O:
  left=np.einsum('j,ije->ie',y,N)%P
  right=np.einsum('i,ije->je',x,N)%P
  rows.extend(np.einsum('ie,k->iek',left,z).reshape(a,E*c)%P)
  rows.extend(np.einsum('je,k->jek',right,z).reshape(b,E*c)%P)
 r2,_,_=rank_reduce(rows)
 print((a,b,c),'R',R,'radial',r,'quotient',r2,'expected',E*c,'total',r*c+r2,'required',a*b*c,flush=True)
 assert r2==E*c

if __name__=='__main__':
 fn=Path(__file__).with_name('literal.json')
 if fn.exists(): fs=json.loads(fn.read_text())
 else:
  fs=[]
  for a,b,c in [(6,6,16),(6,8,17),(7,8,19),(5,12,23),(8,13,24),(5,10,18),(5,6,11),(6,10,15)]:
   R=(a*b*c+a+b+c-3)//(a+b+c-2)
   rng=np.random.default_rng(20261215+a+b+c)
   fs.append(dict(shape=[a,b,c],owners=[[rng.integers(P,size=j).tolist() for j in (a,b,c)] for i in range(R)]))
  fn.write_text(json.dumps(fs,separators=(',',':')))
 for f in fs:verify(f)
 print('PASS')
