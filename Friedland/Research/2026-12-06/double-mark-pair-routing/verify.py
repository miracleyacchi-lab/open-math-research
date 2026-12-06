from collections import Counter
from math import gcd,lcm
import numpy as np

def pars(n,u,v,q,t):
 U,V=u-q,v-q; p=min(q,U)*min(q,V); L=q*(n-2)
 d=max(0,U*V-p-L-t)
 e=max(0,(U-1)*(V-1)-min(q,U-1)*min(q,V-1)-L-t+1) if t else d
 w=max(0,min(q+1,U)*min(q+1,V)-p-1)
 k=max(0,(U-1)*(V-1)-min(q+1,U-1)*min(q+1,V-1)-L-t+2) if t>=2 else e
 return d,e,w,k

def cap(n,u,v,r):
 q,t=divmod(r,n)
 d,e,w,k=pars(n,u,v,q,t)
 if not d:return 0,0
 if not t:return n*d,n*d
 P=n//2 if n%2==0 else (n-3)//2
 pmax=min(t,n-t,P)
 old=n*d-t*(d-e)-pmax*min(d,w)
 best=old
 for p1 in range(pmax+1):
  p2=min(P-p1,(t-p1)//2)
  # s=t-p1-2p2 singleton marks; t+p1 rows <= n
  assert t-p1-2*p2>=0 and t+p1<=n
  new=n*d-t*(d-e)-p1*min(d,w)-2*p2*(e-k)
  best=min(best,new)
 assert 0<=best<=old
 return old,best

cnt=Counter(); largest=Counter();sample=[]
for a in range(3,19):
 for b in range(a,26):
  for c in range(b,min(60,(a-1)*(b-1))+1):
   if a==3 and b==c and b%2:continue
   s=a+b+c-2;r=(a*b*c+s-1)//s; G=lcm(gcd(a,r),gcd(b,r),gcd(c,r))
   caps=[cap(n,u,v,r) for n,u,v in [(a,b,c),(b,a,c),(c,a,b)]]
   old=min(x[0] for x in caps);new=min(x[1] for x in caps)
   oldr=old//G*G;newr=new//G*G
   cnt['formats']+=1
   cnt['old_zero']+=old==0;cnt['new_zero']+=new==0
   cnt['old_rounded_zero']+=oldr==0;cnt['new_rounded_zero']+=newr==0
   cnt['old_sum']+=old;cnt['new_sum']+=new
   cnt['old_rounded_sum']+=oldr;cnt['new_rounded_sum']+=newr
   cnt['strict_rounded_improvement']+=newr<oldr
   if oldr>0 and newr==0:sample.append((a,b,c,r,oldr,newr))
print('small box:',dict(cnt));print('additional zero caps:',sample[:20],flush=True)
for u in range(3,71):
 for v in range(u,101):
  for n in range(v,min(220,(u-1)*(v-1))+1):
   s=n+u+v-2;r=(n*u*v+s-1)//s;q,t=divmod(r,n)
   d,e,w,k=pars(n,u,v,q,t)
   largest['formats']+=1
   if t>=2:
    largest['t_ge_2']+=1
    assert k==0,(n,u,v,q,t,d,e,k)
    largest['positive_e']+=e>0
    if e>0:assert u>=2*q+2 and e<=2*q-1
print('largest-axis:',dict(largest),flush=True)

def rref(A,p):
 A=np.asarray(A,dtype=np.int64).copy()%p
 m,n=A.shape; piv=[];k=0
 for j in range(n):
  z=np.flatnonzero(A[k:,j])
  if not len(z):continue
  i=k+int(z[0]); A[[k,i]]=A[[i,k]]
  A[k]=(A[k]*pow(int(A[k,j]),-1,p))%p
  cs=A[:,j].copy();cs[k]=0
  A=(A-cs[:,None]*A[k])%p
  piv.append(j);k+=1
  if k==m:break
 return A,piv

def ker(A,p):
 R,I=rref(A,p); N=A.shape[1]; J=[j for j in range(N) if j not in I]
 K=np.zeros((N,len(J)),dtype=np.int64)
 K[J,np.arange(len(J))]=1
 if I and J:K[I,:]=-R[:len(I),J]%p
 return K

def rank(A,p):return len(rref(A,p)[1])
def prod(b,c):return np.outer(b,c).ravel()
def ed(K,y,z,B,C,p):
 # matrices for E and projected arms, with columns from basis K
 F=K.T.reshape(K.shape[1],len(y),len(z)); V1=(F@z)%p; V2=(y@F)%p
 E=np.concatenate([V1,V2],axis=1).T
 D=np.concatenate([V1@B.T,V2@C.T],axis=1).T%p
 return E,D

def test(n,u,v,q,t,p,rng):
 U,V=u-q,v-q;d,e,w,k=pars(n,u,v,q,t)
 if d==0 or t<2:return False
 B=rng.integers(0,p,(q,n,U));C=rng.integers(0,p,(q,n,V)); Y=rng.integers(0,p,(t,U)); Z=rng.integers(0,p,(t,V))
 P=B[:,0]-B[:,1];Q=C[:,0]-C[:,1]
 rad=[prod(y,z) for y,z in zip(Y,Z)]
 base=[prod(b,c) for b in P for c in Q]+rad
 free=[prod(b,c) for b,c in zip(rng.integers(0,p,(q*(n-2),U)),rng.integers(0,p,(q*(n-2),V)))]
 K=ker(np.array(base+free),p);assert K.shape[1]==d
 E1,D1=ed(K,Y[0],Z[0],P,Q,p);E2,D2=ed(K,Y[1],Z[1],P,Q,p)
 assert d-rank(np.vstack([E1,D2]),p)==k
 assert d-rank(np.vstack([E2,D1]),p)==k
 M=np.vstack([np.hstack([E1,E1]),np.hstack([E2,2*E2]),np.hstack([D1,np.zeros_like(D1)]),np.hstack([D2,np.zeros_like(D2)])])%p
 assert 2*d-rank(M,p)==2*k
 # actual regularized pair, not common K degeneration
 Ks=[]
 for h in [0,1]:
  W=base+[prod(B[j,l]-B[j,h],C[j,l]-C[j,h]) for j in range(q) for l in range(2,n)]
  Kh=ker(np.array(W),p);assert Kh.shape[1]==d
  Ks.append(Kh)
 blocks=[]
 for alpha,lamb in enumerate([1,2]):
  E0,D0=ed(Ks[0],Y[alpha],Z[alpha],B[:,0],C[:,0],p)
  E1,D1=ed(Ks[1],Y[alpha],Z[alpha],B[:,1],C[:,1],p)
  blocks.append(np.hstack([np.vstack([E0,D0]),lamb*np.vstack([E1,D1])]))
 assert 2*d-rank(np.vstack(blocks),p)<=2*k
 return True

rng=np.random.default_rng(20261206)
# Arbitrary grouped sizes, including examples with positive k, and all three axes of critical cases.
candidates=[]
for n in range(3,11):
 for u in range(3,10):
  for v in range(u,12):
   for q in range(1,min(u,v)):
    for t in range(2,n):
     d,e,w,k=pars(n,u,v,q,t)
     if d>0:candidates.append((n,u,v,q,t))
critical=[]
for a in range(3,10):
 for b in range(a,13):
  for c in range(b,min(25,(a-1)*(b-1))+1):
   r=(a*b*c+a+b+c-3)//(a+b+c-2)
   for n,u,v in [(a,b,c),(b,a,c),(c,a,b)]:
    q,t=divmod(r,n)
    if t>=2 and pars(n,u,v,q,t)[0]>0:critical.append((n,u,v,q,t))
positive=[x for x in candidates if pars(*x)[3]>0]
zero=[x for x in candidates if pars(*x)[3]==0]
choose=lambda L,n:[L[i] for i in rng.choice(len(L),min(n,len(L)),replace=False)]
configs=choose(positive,40)+choose(zero,40)+choose(critical,60)
for p in [1009,1013]:
 counts=Counter()
 for conf in configs:
  assert test(*conf,p,rng)
  counts['configurations']+=1
  counts['positive_kappa']+=pars(*conf)[3]>0
  counts['zero_kappa']+=pars(*conf)[3]==0
 print('GF',p,dict(counts),flush=True)
