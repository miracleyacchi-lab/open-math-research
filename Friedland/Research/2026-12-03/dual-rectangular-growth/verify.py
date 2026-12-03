from math import gcd
import numpy as np

def rank(M,prime):
 M=np.array(M,dtype=np.int64,copy=True)%prime; h,w=M.shape;k=0;cols=[]
 for j in range(w):
  nz=np.flatnonzero(M[k:,j]);
  if not len(nz):continue
  i=k+int(nz[0]);M[[i,k]]=M[[k,i]];M[k,j:]=M[k,j:]*pow(int(M[k,j]),-1,prime)%prime
  M[k+1:,j:]=(M[k+1:,j:]-M[k+1:,j,None]*M[k,None,j:])%prime
  cols.append(j);k+=1
  if k==h:break
 return k,cols

def det_transpose(M,prime):
 A=np.array(M.T,dtype=np.int64,copy=True)%prime;n=A.shape[0];d=1
 for i in range(n):
  nz=np.flatnonzero(A[i:,i]);
  if not len(nz):return 0
  j=i+int(nz[0]);
  if j!=i:A[[j,i]]=A[[i,j]];d=-d
  v=int(A[i,i]);d=d*v%prime
  f=A[i+1:,i]*pow(v,-1,prime)%prime
  A[i+1:,i:]=(A[i+1:,i:]-f[:,None]*A[i,None,i:])%prime
 return d%prime

def two_arm(a,u,t,p,prime,seed):
 q=a*u-p*u//t; assert p*u%t==0
 rng=np.random.Generator(np.random.PCG64(seed))
 x=rng.integers(0,prime,(p+q,a));y=rng.integers(0,prime,(q,u));z=rng.integers(0,prime,(p,t));Iu=np.eye(u,dtype=np.int64);It=np.eye(t,dtype=np.int64)
 return np.column_stack([np.einsum('a,ui,z->auzi',x[j],Iu,z[j]).reshape(a*u*t,u) for j in range(p)]+[np.einsum('a,u,zi->auzi',x[p+j],y[j],It).reshape(a*u*t,t) for j in range(q)])

def local(a,b,t,p,R,prime,seed):
 rng=np.random.Generator(np.random.PCG64(seed))
 x=rng.integers(0,prime,(R,a));y=rng.integers(0,prime,(R,b));z=np.zeros((R,t),dtype=np.int64)
 z[:p]=[[pow(i+1,j,prime) for j in range(t)] for i in range(p)]
 Ia=np.eye(a,dtype=np.int64);Ib=np.eye(b,dtype=np.int64);It=np.eye(t,dtype=np.int64)
 parts=[]
 for j in range(R):
  if j<p:
   parts += [np.einsum('ai,b,t->abti',Ia,y[j],z[j]).reshape(a*b*t,a),np.einsum('a,bi,t->abti',x[j],Ib,z[j]).reshape(a*b*t,b)]
  parts += [np.einsum('a,b,ti->abti',x[j],y[j],It).reshape(a*b*t,t)]
 return np.column_stack(parts)

def check(M,prime):
 r,cols=rank(M,prime);assert r==M.shape[0]
 d=det_transpose(M[:,cols],prime);assert d!=0
 return M.shape,r,d

def arithmetic():
 covered=dual_only=0
 for a in range(2,31):
  for t in range(1,81):
   for p in range(t,(a-1)*t+1):
    g=gcd(p,t);v=t//g;m=p//g;d,k=divmod(m,v);e,j=divmod(a*v-m,v)
    old=(k==0 or k<=a-d-1);dual=(j==0 or j<=a-e-1)
    if v<=a:
     assert old or dual
     covered+=1;dual_only+=not old
     q=a*v-m;assert q*t+p*v==a*v*t and q>=v
 for i in range(101):
  for n in range(101):
   a=5+5*i;b=42+70*n;c=30+70*i+55*n+125*i*n;r=84+196*i+154*n+350*i*n
   assert r*(a+b+c-2)==a*b*c
   x,y,z=sorted([a,b,c]);assert x>=5 and z<=(x-1)*(y-1)
   assert (a*b-r)*5==14*(a+b-2) and r%14==0 and r//14*5==c
 print('arithmetic covered',covered,'dual_only',dual_only,'family',10201)

if __name__=='__main__':
 print('numpy',np.__version__)
 for prime in [1009,1013]:
  for a,u,t,p in [(3,3,3,5),(5,5,5,14),(5,5,10,28),(5,10,15,42),(6,6,6,23),(4,4,12,33),(6,5,10,34)]:
   print('block',prime,(a,u,t,p),check(two_arm(a,u,t,p,prime,601),prime),flush=True)
  for a,b,t,p,R in [(5,12,5,14,18),(5,17,5,14,29),(5,17,10,28,29),(5,22,10,28,40)]:
   print('local',prime,(a,b,t,p,R),check(local(a,b,t,p,R,prime,602),prime),flush=True)
 arithmetic()
