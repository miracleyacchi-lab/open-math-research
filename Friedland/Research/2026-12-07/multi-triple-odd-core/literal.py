"""Independent literal full three-arm comparison on short blocks."""
from verify import *

def check(h,k,q,p):
 a=2*h+1;m=h+2*q;t=4*k-a;D=a*h*h-k*(2*a-3);rng=np.random.default_rng(121207+h+100*q+p)
 G,T,Y,Z,_=layout(h,k)
 Y0=[[i-1 for i in s] for s in Y];Z0=[[i-h-1 for i in s] for s in Z]
 points=[]
 for i in range(k):
  x=np.eye(a,dtype=np.int64)[i];y=np.eye(m,dtype=np.int64)[i];points.append((x,y,y.copy()))
 for block in range(q):
  X=random_basis(a,G,p,rng);U=random_basis(h,Y0,p,rng);V=random_basis(h,Z0,p,rng)
  la=rng.choice(p,a,replace=False);mu=rng.choice(p,a,replace=False)
  for j in range(a):
   y=np.zeros(m,dtype=np.int64);z=y.copy()
   if 1<=j<=h:y[:h]=U[:,j-1]
   if j>h:z[:h]=V[:,j-h-1]
   y[h+2*block:h+2*block+2]=[1,la[j]];z[h+2*block:h+2*block+2]=[1,mu[j]]
   points.append((X[:,j],y,z))
 rows=[];A=np.eye(a,dtype=np.int64);B=np.eye(m,dtype=np.int64)
 for x,y,z in points:
  for v in A:rows.append(np.einsum('i,j,k->ijk',v,y,z).ravel()%p)
  for v in B:rows.append(np.einsum('i,j,k->ijk',x,v,z).ravel()%p)
  for v in B:rows.append(np.einsum('i,j,k->ijk',x,y,v).ravel()%p)
 r=rank(rows,p);want=a*m*m-max(0,D-t*q)
 print(f'literal a={a} m={m} r={len(points)} p={p} rank={r} expected={want}',flush=True)
 assert r==want
if __name__=='__main__':
 for p in (1009,1013):
  check(3,2,1,p);check(3,2,2,p);check(8,5,1,p);check(8,5,2,p)
