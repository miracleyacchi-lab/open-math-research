"""Exact integer/finite-field checks of the paper arguments. Not a universal proof."""
import numpy as np
from collections import Counter
from itertools import combinations
from random import Random

def rref(A,p):
 A=np.array(A,dtype=np.int64,copy=True)%p;n,m=A.shape;k=0;piv=[]
 for j in range(m):
  if k==n:break
  z=np.flatnonzero(A[k:,j]);
  if not len(z):continue
  l=k+int(z[0]);A[[k,l]]=A[[l,k]];A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
  f=A[:,j].copy();f[k]=0;A[:,j:]=(A[:,j:]-f[:,None]*A[k,j:])%p;piv.append(j);k+=1
 return A,piv

def rank(A,p):return len(rref(A,p)[1])
def null(A,p):
 B,piv=rref(A,p);free=[j for j in range(B.shape[1]) if j not in piv];Q=np.zeros((B.shape[1],len(free)),dtype=np.int64)
 Q[free,np.arange(len(free))]=1;Q[piv,:]=-B[:len(piv),free]%p;return Q

def cross(i,j):return {(i,j),(j,i)}
def roots(a,b,i):return {(i,j) for j in range(b) if j!=i}|{(j,i) for j in range(a) if j!=i}
def allcross(ids):return set().union(*(cross(i,j) for i,j in combinations(ids,2)))
def nodes(a,b,p,rng):
 for trial in range(10000):
  U=[rng.randrange(1,p) for _ in range(a)];V=[rng.randrange(1,p) for _ in range(b)];D={(i,j):u*v%p for i,u in enumerate(U) for j,v in enumerate(V)}
  if len(set(D.values()))==a*b:return D
 raise RuntimeError('distinct product node search exhausted')
def ev(S,x,D,p):
 t=1
 for ij in S:t=t*(x-D[ij])%p
 return t

def pair_model(a,b,L,d,p):
 h=a+b-2;s=L+2;r=a*b-h-d;assert s<=min(a,b,r) and 2*d<=L*h
 rng=Random(10000000+a*100000+b*1000+L*100+d+p);D=nodes(a,b,p,rng)
 A=roots(a,b,L);B=roots(a,b,L+1);Cs=[roots(a,b,i) for i in range(L)]
 common=allcross(range(L));fa=common|set().union(*(cross(i,L+1) for i in range(L)));fb=common|set().union(*(cross(i,L) for i in range(L)))
 assert len(fa)==len(fb)==L*(L+1) and not fa&A and not fb&B
 ext=[C-set().union(*(cross(i,j) for j in range(s) if j!=i)) for i,C in enumerate(Cs)];M=h-2*(L+1);assert all(len(E)==M for E in ext)
 for trial in range(10):
  ts=rng.sample(range(1,p),L);mat=[]
  for i,C in enumerate(Cs):
   for ij in sorted(C):
    x=D[ij];z=[pow(x,j,p) for j in range(d)];mat.append([ev(A,x,D,p)*u%p for u in z]+[ts[i]*ev(B,x,D,p)*u%p for u in z])
  rr=rank(mat,p)
  if rr==2*d:break
 assert rr==2*d,(a,b,L,d,p,rr)
 t=max(0,d-L*(L+1))
 if t:
  EA=A-set().union(*(cross(L,j) for j in range(s) if j!=L));EB=B-set().union(*(cross(L+1,j) for j in range(s) if j!=L+1));red=[]
  for i,E in enumerate(ext):
   for ij in sorted(E):
    x=D[ij];z=[pow(x,j,p) for j in range(t)];red.append([ev(EA,x,D,p)*u%p for u in z]+[ts[i]*ev(EB,x,D,p)*u%p for u in z])
  assert rank(red,p)==2*t
 print('PAIR_MODEL',a,b,L,d,p,'rank',rr,'reduced',2*t,flush=True)

def cyclic_chart(a,b,q,d,p):
 h=a+b-2;s=2*q+2;r=a*b-h-d;assert s<=min(a,b,r) and d>=q*h
 own=list(range(q));prev=list(range(q,2*q));i=2*q;j=i+1
 primary=set().union(*(roots(a,b,x) for x in own))-roots(a,b,i);transfer=allcross(prev+[j])
 assert len(primary)==q*h-q*(q+1) and len(transfer)==q*(q+1) and not primary&transfer and not transfer&roots(a,b,i)
 D=nodes(a,b,p,Random(a*1000+b*10+q+p));mat=[[pow(D[ij],z,p) for z in range(d)] for ij in sorted(primary|transfer)];assert rank(mat,p)==q*h
 if s<min(a,b,r):
  extra=roots(a,b,s)-roots(a,b,i)-primary-transfer;assert len(extra)==h-2*(q+1)
  assert rank(mat+[[pow(D[ij],z,p) for z in range(d)] for ij in sorted(extra)],p)==min(d,q*h+h-2*(q+1))
 print('CYCLIC_LOCAL',a,b,q,d,p,q*h,flush=True)

def normal_data(a,b,r,p,seed):
 rng=np.random.default_rng(seed);X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
 W=(X[:,:,None]*Y[:,None,:]%p).reshape(r,a*b);Q=null(W,p);K=a*b-r;h=a+b-2;assert Q.shape==(a*b,K)
 D=[];N=[]
 for x,y in zip(X,Y):
  E=np.vstack([np.kron(np.eye(a,dtype=np.int64),y),np.kron(x,np.eye(b,dtype=np.int64))])@Q%p;B,piv=rref(E,p);assert len(piv)==h;D.append(B[:h]);N.append(null(B[:h],p))
 return X,Y,Q,D,N

def params(a,b,c):
 h=a+b-2;r=(a*b*c+h+c-1)//(h+c);d=a*b-r-h;k=r-c;q,w=divmod(d,h);L=(2*d+h-1)//h
 single=next(j for j in range(1,a) if j==a-1 or j*(h-j-1)>=d)
 return h,r,d,k,q,w,L,single

def global_test(a,b,c,p,mode):
 h,r,d,k,q,w,L,single=params(a,b,c);G=np.zeros((k,c),dtype=np.int64);rng=Random(7000+a*100+b+c+p)
 if mode=='pair':
  off=0
  for i in range(0,c-1,2):
   for j in range(off,off+L):G[j,i]=1;G[j,i+1]=rng.randrange(1,p)
   off+=L
  if c%2:G[off:off+single,c-1]=1;off+=single
  assert off<=k
 else:
  for i in range(c):
   for j in range(i*q,(i+1)*q):G[j,i]=1;G[j,(i+1)%c]=rng.randrange(1,p)
  if mode=='cycle':assert w==0
  if mode=='residual':
   for j in range(c*q,k):
    for i in range(c):G[j,i]=rng.randrange(1,p)
 X,Y,Q,D,N=normal_data(a,b,r,p,a*100000+b*1000+c+p);E=np.zeros((k*h,c*d),dtype=np.int64)
 for j in range(k):
  for i in np.flatnonzero(G[j]):E[j*h:(j+1)*h,i*d:(i+1)*d]=(D[j]@N[k+i]%p)*int(G[j,i])%p
 rr=rank(E,p)
 print('ACTUAL',mode,a,b,c,p,'r',r,'d',d,'rank',rr,'target',c*d,flush=True)
 if mode!='residual':assert rr==c*d
 if a*b*c<=750:
  Z=np.concatenate([-G.T,np.eye(c,dtype=np.int64)],axis=1).T%p;ia=np.eye(a,dtype=np.int64);ib=np.eye(b,dtype=np.int64);ic=np.eye(c,dtype=np.int64);M=[]
  for x,y,z in zip(X,Y,Z):
   M.extend(np.kron(np.kron(u,y),z)%p for u in ia);M.extend(np.kron(np.kron(x,v),z)%p for v in ib);M.extend(np.kron(np.kron(x,y),t)%p for t in ic)
  rk=rank(M,p);assert rk==a*b*c-c*d+rr;print('DIRECT_TANGENT',a,b,c,p,rk,'of',a*b*c,flush=True)
 return rr==c*d

def coverage():
 counts=Counter();ex={}
 for a in range(5,31):
  for b in range(a,61):
   for c in range(b,(a-1)*(b-1)+1):
    h=a+b-2;r=(a*b*c+h+c-1)//(h+c);d=a*b-r-h
    if d<h:continue
    h,r,d,k,q,w,L,single=params(a,b,c);B=k-c*q;assert B*h>=c*w and 2*q+2<a
    pair=L+2<=a and c//2*L+c%2*single<=k;cyc=w==0
    counts['region']+=1;counts['pair']+=pair;counts['cycle']+=cyc;counts['both']+=pair and cyc;counts['union']+=pair or cyc;counts['odd_L_pair']+=pair and L%2;counts['perfect_union']+=(pair or cyc) and r*(h+c)==a*b*c
    if not pair and cyc:ex.setdefault('cycle_only',(a,b,c,r,d,k))
    if not pair and not cyc:ex.setdefault('unresolved',(a,b,c,r,d,k))
 print('COVERAGE',dict(counts),ex,flush=True)

if __name__=='__main__':
 import sys
 mode=sys.argv[1] if len(sys.argv)>1 else 'local'
 if mode=='coverage':coverage()
 if mode=='local':
  cases=[]
  for a in range(5,15):
   for b in (a,a+4,2*a):
    h=a+b-2
    for L in range(2,a-1):
     for d in sorted({max(h,L*(L+1)),L*h//2}):
      if h<=d<=L*h//2 and a*b-h-d>=L+2:cases.append((a,b,L,d))
  for a,b,L,d in cases[::max(1,len(cases)//45)]:pair_model(a,b,L,d,1000003)
  for a,b,L,d in [(6,8,3,16),(7,7,3,18),(9,14,5,52),(10,18,7,90)]:
   if 2*d<=L*(a+b-2):pair_model(a,b,L,d,1000033)
  for a,b,q,d in [(5,8,1,11),(6,8,1,16),(7,7,2,24),(9,14,2,52),(11,16,4,100),(15,22,5,180)]:
   for p in (1000003,1000033):cyclic_chart(a,b,q,d,p)
 if mode=='global':
  for a,b,c,m in [(5,6,6,'pair'),(5,8,9,'cycle'),(6,8,8,'pair'),(6,9,9,'pair'),(7,14,14,'pair'),(5,5,5,'residual'),(6,6,7,'residual'),(7,8,8,'residual')]:
   for p in (1009,1013):global_test(a,b,c,p,m)
