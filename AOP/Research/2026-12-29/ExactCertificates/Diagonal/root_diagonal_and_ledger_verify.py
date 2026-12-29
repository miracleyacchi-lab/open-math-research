import json,numpy as np
from pathlib import Path
p=1009
def rank(rows):
 A=np.asarray(rows,dtype=np.int64)%p;r=0
 for j in range(A.shape[1]):
  nz=np.flatnonzero(A[r:,j])
  if not len(nz):continue
  k=r+int(nz[0]);A[[r,k]]=A[[k,r]]
  A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
  A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%p
  r+=1
  if r==len(A):break
 return r
def prod(u,v,w):return np.einsum('i,j,k->ijk',u,v,w).reshape(-1)
def cr(z):
 a,b,c=z['dims'];rows=[]
 for u,v in z['left']:
  for e in np.eye(c,dtype=int):rows.append(prod(u,v,e))
 for u,w in z['right']:
  for e in np.eye(b,dtype=int):rows.append(prod(u,e,w))
 assert rank(rows)==z['rank'];print('PASS literal cross',z['dims'],z['rank'])
x=json.load(open('AOP-Three-Axis-Diagonal-Literal-Base-Certificates-20261230.json'));t=x['tangent'];a,b,c=t['dims'];rows=[]
for u,v,w in t['points']:
 for e in np.eye(a,dtype=int):rows.append(prod(e,v,w))
 for e in np.eye(b,dtype=int):rows.append(prod(u,e,w))
 for e in np.eye(c,dtype=int):rows.append(prod(u,v,e))
assert rank(rows)==32;print('PASS literal tangent',t['dims'],32)
cr(x['cross']);cr(json.load(open('AOP-Anchored-Cross-232-Verification-20261230.json')))
l=json.load(open('AOP-Five-Signed-Gates-Floor-Finite-Ledger-20261230.json'))
allrows={}
for partset in l['files']:
 rows=[]
 for part in partset['parts']:
  lines=Path(part['path']).read_text().splitlines();assert lines[0]=='a\tb\tc\tr_floor\tE'
  rr=[list(map(int,s.split('\t'))) for s in lines[1:]]
  assert len(rr)==part['rows'] and rr[0]==part['first'] and rr[-1]==part['last']
  for a,b,c,r,E in rr:
   assert a==5 and 41<=b<2600 and b+3<c and 2*b<E and r==5*b*c//(b+c+3) and E==5*b-r
  rows.extend(rr)
 assert len(rows)==partset['total'];assert len({tuple(r) for r in rows})==len(rows)
 assert rows==sorted(rows,key=lambda r:(r[1],r[2]));allrows[partset['kind']]=rows
minmap={}
for r in allrows['Uncovered']:
 key=(r[1],r[3]);minmap.setdefault(key,r)
assert list(minmap.values())==allrows['Minimal-c-by-b-r']
print('PASS finite gate ledger rows 5164, unique min-c groups 5157 exact; not proof of residual predicate or full scan recomputation.')
