import numpy as np
from itertools import product
P=1009
rng=np.random.default_rng(1801)
def rank(A):
 A=np.array(A,dtype=np.int64)%P
 r=0
 for j in range(A.shape[1]):
  v=np.flatnonzero(A[r:,j])
  if not len(v):continue
  i=r+v[0];A[[r,i]]=A[[i,r]]; A[r]=A[r]*pow(int(A[r,j]),-1,P)%P
  A[r+1:]=(A[r+1:]-A[r+1:,j,None]*A[r])%P
  r+=1
  if r==A.shape[0]:break
 return r
def conditions(p,k,n,s,q,j,N):
 if q==1:return True,False
 B=p-k;C=n-s;d=q-1;A=p-1-j;Z,l=divmod(A,d)
 sep=N<=C*B+C*A//d+(s*B//d if d<=s else 0)
 M=max(0,N-C*(B+Z));h=min(s,d);v=max(0,M-B)
 hybrid=h*v+(d-h)*M<=C*l and (h==0 or v<=C) and (d==h or M<=C)
 return sep,hybrid
def check(p,k,n,s,q,j,N):
 F=rng.integers(P,size=(q,p))
 if j:F[:,s]=0
 X=rng.integers(P,size=(N,p));Y=rng.integers(P,size=(N,n))
 rows=[]
 for h in range(N):
  row=np.zeros((N,q),dtype=np.int64);row[h]=F@X[h]%P;rows.append(row.ravel())
 for u in range(n):
  for i in range(p):
   z=X[:,i]*Y[:,u]%P
   if u<s:
    if i>=k:rows.append(np.outer(z,F[:,u]).ravel())
   elif i<k:rows.append(np.outer(z,F[:,i]).ravel())
   else:
    for e in np.eye(q,dtype=np.int64):rows.append(np.outer(z,e).ravel())
 return rank(rows)
counts={'separate':0,'hybrid only':0};retry=0
for p,k,n,s,j in product(range(3,8),range(2,8),range(1,5),range(1,5),range(2)):
 if k>p or s>min(k,n) or (j and s==k):continue
 for q in range(1,p-j+1):
  valid=[N for N in range(1,p*n-s+1) if any(conditions(p,k,n,s,q,j,N))]
  if not valid:continue
  for N in sorted(set([valid[-1],valid[max(0,len(valid)-2)]])):
   sep,hyb=conditions(p,k,n,s,q,j,N)
   for attempt in range(5):
    if check(p,k,n,s,q,j,N)==N*q:break
    retry+=1
   else:raise AssertionError((p,k,n,s,q,j,N,sep,hyb))
   counts['separate' if sep else 'hybrid only']+=1
print('PASS',counts,'retries',retry,'prime',P)
for p,k,n,H,s,q in [(14,6,3,16,1,4),(18,6,4,22,1,5),(18,7,4,25,1,5),(19,6,4,22,1,5),(20,7,4,28,1,6),(24,7,4,30,1,6)]:
 N=p*n-H-s
 assert conditions(p,k,n,s,q,0,N)==(False,True)
 got=check(p,k,n,s,q,0,N)
 assert got==N*q,(p,k,n,H,s,q,N,got)
 print('CATALOG',p,k,n,H,s,q,'rank',got)
