import json,numpy as np
from pathlib import Path
x=json.load(open('five_diagonal.json'));p=x['modulus']
def rank(rows,n):
 A=np.array(rows,dtype=np.int64).reshape((-1,n))%p;r=0
 for j in range(n):
  k=np.flatnonzero(A[r:,j])
  if not len(k):continue
  k=r+int(k[0]);A[[r,k]]=A[[k,r]]
  A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
  A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%p
  r+=1
  if r==len(A):break
 return r
def kron3(u,v,w):return np.einsum('i,j,k->ijk',u,v,w).reshape(-1)
t=x['tangent'];a,b,c=t['dims'];rows=[]
for u,v,w in t['points']:
 for e in np.eye(a,dtype=int):rows.append(kron3(e,v,w))
 for e in np.eye(b,dtype=int):rows.append(kron3(u,e,w))
 for e in np.eye(c,dtype=int):rows.append(kron3(u,v,e))
assert rank(rows,a*b*c)==84
z=x['cross'];a,b,c=z['dims'];rows=[]
for u,v in z['left']:
 for e in np.eye(c,dtype=int):rows.append(kron3(u,v,e))
for u,w in z['right']:
 for e in np.eye(b,dtype=int):rows.append(kron3(u,e,w))
assert rank(rows,a*b*c)==29
print('PASS literal raw tangent 84/84, actual cross-direction matrix 29/29 mod1009')
for k in (15951,43521):
 D=2*k+1;assert pow(3,k-1,D)==1;print('PASS ternary residue',k,D,1)
