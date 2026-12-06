import numpy as np
from numba import njit
from scan import exclude

@njit
def rr(A,p):
 A=A.copy()%p;i=0;piv=[]
 for j in range(A.shape[1]):
  k=i
  while k<A.shape[0] and A[k,j]==0:k+=1
  if k==A.shape[0]:continue
  tmp=A[i].copy();A[i]=A[k];A[k]=tmp
  a=A[i,j];inv=1;e=p-2
  while e:
   if e%2:inv=inv*a%p
   a=a*a%p;e//=2
  A[i,j:]=A[i,j:]*inv%p
  for k in range(A.shape[0]):
   if k!=i and A[k,j]:A[k,j:]=(A[k,j:]-A[k,j]*A[i,j:])%p
  piv.append(j);i+=1
  if i==A.shape[0]:break
 return A,piv

def rank(A,p):return len(rr(np.asarray(A,dtype=np.int64),p)[1])
def null(A,p):
 B,piv=rr(np.asarray(A,dtype=np.int64),p);free=[j for j in range(B.shape[1]) if j not in piv];C=np.zeros((B.shape[1],len(free)),dtype=np.int64)
 for i,j in enumerate(free):
  C[j,i]=1
  for a,b in enumerate(piv):C[b,i]=-B[a,j]%p
 return C

def normals(u,v,d,p,rng,count):
 D=u+v-2+d;r=u*v-D
 X=rng.integers(0,p,(r,u));Y=rng.integers(0,p,(r,v));H=null(np.einsum('ri,rj->rij',X,Y).reshape(r,u*v),p)
 if H.shape[1]!=D:return None
 H=H.reshape(u,v,D);Ks=[]
 for i in range(count):
  A=np.vstack([np.einsum('i,ijk->jk',X[i],H),np.einsum('j,ijk->ik',Y[i],H)])%p
  K=null(A,p)
  if K.shape[1]!=d:return None
  Ks.append(K)
 return Ks

def local(K,s,d,c,h,p,rng):
 A=K[:s+1];B=K[s+1:2*s+1];D=s*d+c
 SA=np.hstack(A);SB=np.hstack(B);R=null(SA,p)
 assert R.shape[1]==h and rank(SB,p)==s*d
 parts=[A[i]@R[i*d:(i+1)*d]%p for i in range(s+1)]
 W=np.hstack(parts);assert all(rank(w,p)==h for w in parts) and rank(W,p)==s*h
 # W is intersection of sums omitting one of A.
 L=np.vstack([null(np.hstack(A[:j]+A[j+1:]).T,p).T for j in range(s+1)])
 assert rank(L,p)==D-s*h and not np.any(L@W%p)
 LB=null(SB.T,p).T
 z=rng.integers(0,p,s+1);M=sum(z[i]*parts[i] for i in range(s+1))%p
 gain=rank(LB@M%p,p)
 # exact triangular rank: no limiting argument needed.
 T=np.vstack([np.hstack([SA,np.zeros_like(SB)]),np.hstack([np.hstack([z[i]*A[i]%p for i in range(s+1)]),SB])])
 assert rank(T,p)==D+s*d+gain
 return gain

def full_gale(K,G,p):return np.vstack([np.hstack([G[j,i]*K[i]%p for i in range(len(K))]) for j in range(G.shape[0])])

def main():
 cases=[]
 for u in range(4,13):
  for v in range(u,18):
   for d in range(2,u+v-3):
    D=u+v-2+d;r=u*v-D;s,c=divmod(D,d);h=d-c
    if c and r>=2*s+3 and u<2*s+1:
     div,inc=exclude(u,v,r,s,c,h)
     if div or inc:cases.append((u,v,d,s,c,h,div,inc))
 rng0=np.random.default_rng(61206)
 # stratify; include actual d=2 perfect example.
 strata=[ [x for x in cases if x[-2] and not x[-1] and min(x[4:6])>1], [x for x in cases if x[-1] and not x[-2]], [x for x in cases if x[4]==1 or x[5]==1] ]
 selected=[]
 for st in strata:
  selected.extend(st[j] for j in rng0.choice(len(st),min(12,len(st)),replace=False))
 selected=list(dict.fromkeys(selected));selected.append((10,15,2,12,1,1,True,False))
 for p in (1009,1013):
  rng=np.random.default_rng(61206+p);maximal=exact=tries=0
  for u,v,d,s,c,h,div,inc in selected:
   for attempt in range(8):
    tries+=1;K=normals(u,v,d,p,rng,2*s+1)
    if K is None:continue
    g=local(K,s,d,c,h,p,rng)
    if g>0:break
   else:raise AssertionError((u,v,d,s,c,h,p))
   maximal+=g==min(h,c);exact+=min(h,c)==1
  print('GF',p,'actual local',len(selected),'maximal gains',maximal,'exact endpoint theorem',exact,'attempts',tries,flush=True)
  for u,v,n,r in [(4,8,10,16),(5,11,25,36),(6,10,29,41)]:
   d=u*v-r-u-v+2;D=u*v-r;t=r-n;s,c=divmod(D,d);h=d-c;x=r-s*t;y=(s+1)*t-r;z=min(x,y)
   K=normals(u,v,d,p,rng,r);assert K is not None
   G=np.zeros((t,r),dtype=np.int64);i=j=0
   for _ in range(z):
    G[j,i:i+s+1]=1;G[j+1,i:i+s+1]=rng.integers(0,p,s+1);G[j+1,i+s+1:i+2*s+1]=1;i+=2*s+1;j+=2
   for size,count in [(s+1,x-z),(s,y-z)]:
    for _ in range(count):G[j,i:i+size]=1;i+=size;j+=1
   assert i==r and j==t
   rg=rank(full_gale(K,G,p),p);assert rg>=r*d-(x*h-z)
   dense=rank(full_gale(K,rng.integers(0,p,(t,r)),p),p)
   assert dense==r*d
   print('GF',p,'actual global Gale',u,v,n,r,'paired',rg,'dense',dense,'target',r*d,flush=True)
  # Negative control: full subset sum ranks do not force a gain.
  for s,d,c in [(2,3,1),(3,4,2),(5,2,1),(4,5,4)]:
   h=d-c;D=s*d+c;K=[]
   for i in range(1,2*s+2):
    W=np.kron(np.array([pow(i,j,p) for j in range(s)])[:,None],np.eye(h,dtype=np.int64));V=np.kron(np.array([pow(i,j,p) for j in range(s+1)])[:,None],np.eye(c,dtype=np.int64))
    K.append(np.block([[W,np.zeros((s*h,c),dtype=np.int64)],[np.zeros(((s+1)*c,h),dtype=np.int64),V]]))
   assert local(K,s,d,c,h,p,rng)==0
   assert rank(full_gale(K,rng.integers(0,p,(2,len(K))),p),p)==len(K)*d-h
  print('GF',p,'split canonical obstruction controls 4 PASS',flush=True)
if __name__=='__main__':main()
