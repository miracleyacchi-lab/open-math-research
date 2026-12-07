"""Exact GF(p) checks of generic marked-core routing; no float rank."""
import numpy as np
from scan import parms,cap

def rref(A,p):
 A=np.array(A,dtype=np.int64).copy()%p; piv=[]; r=0
 for j in range(A.shape[1]):
  if r==A.shape[0]:break
  ix=np.flatnonzero(A[r:,j]);
  if not ix.size:continue
  u=r+int(ix[0]);A[[r,u]]=A[[u,r]];A[r]=A[r]*pow(int(A[r,j]),-1,p)%p
  a=A[:,j].copy();a[r]=0;A=(A-a[:,None]*A[r])%p;piv.append(j);r+=1
 return A,piv

def rank(A,p):return len(rref(A,p)[1])
def null(A,p):
 R,P=rref(A,p);n=A.shape[1];F=[i for i in range(n) if i not in P];N=np.zeros((n,len(F)),np.int64);N[F]=np.eye(len(F),dtype=np.int64);N[P]=-R[:len(P),F]%p;assert not np.any(A@N%p);return N

def inv(A,p):
 n=len(A);R,P=rref(np.concatenate([A,np.eye(n,dtype=np.int64)],1),p)
 return R[:,n:] if P==list(range(n)) else None

def randmat(rng,n,p):
 while True:
  A=rng.integers(p,size=(n,n),dtype=np.int64);I=inv(A,p)
  if I is not None:return A,I

def ev(u,v,N,p):return np.outer(u,v).ravel()@N%p

def marks(h,k,p,rng):
 while True:
  Y=rng.integers(p,size=(k,h),dtype=np.int64);Z=rng.integers(p,size=(k,h),dtype=np.int64)
  E=np.array([np.outer(y,z).ravel() for y,z in zip(Y,Z)])
  if rank(E,p)==k:return Y,Z,null(E,p)

def arm(Y,Z,N,l,p):
 h=Y.shape[1];I=np.eye(h,dtype=np.int64)
 return np.array([ev(u,Z[l],N,p) for u in I]+[ev(Y[l],v,N,p) for v in I])

def local_tests():
 n=0
 for p in [1009,1013]:
  rng=np.random.default_rng(p)
  for h in range(2,9):
   for k in range(h+1,min(h*h,h+6)+1):
    Y,Z,N=marks(h,k,p,rng);Q=N.shape[1]
    if not Q:continue
    for l in [0,k-1]:
     H=arm(Y,Z,N,l,p);assert rank(H,p)==min(Q,2*h-2)
     # two independently chosen rank-one scalar rows, common rows and one shared contraction
     for P,C0,C1 in [(0,1,2),(Q//3,Q//2,Q//4),(Q,0,0),(0,Q,Q)]:
      common=np.array([ev(rng.integers(p,size=h),rng.integers(p,size=h),N,p) for _ in range(P)],dtype=np.int64).reshape(P,Q)
      rows=[]
      for j,C in enumerate([C0,C1]):
       extra=np.array([ev(rng.integers(p,size=h),rng.integers(p,size=h),N,p) for _ in range(C)],dtype=np.int64).reshape(C,Q)
       W=np.concatenate([common,extra]);R=np.zeros((len(W),2*Q),np.int64);R[:,j*Q:(j+1)*Q]=W;rows.append(R)
      A=max(0,Q-P);rem=[max(0,A-C) for C in [C0,C1]];bound=sum(rem)-min(sum(rem),A,2*h-2)
      J=np.concatenate(rows+[np.concatenate([H,H],1)])
      got=2*Q-rank(J,p)
      if got!=bound: # accidental finite-field degeneracy is a failure, not proof
       raise AssertionError((h,k,P,C0,C1,p,got,bound))
      n+=1
 print('LOCAL_GENERIC_MARKS',n,'PASS',flush=True)

def intervals(counts,k):
 # b_i - 2 i l lower envelope; unused labels discarded.
 s=len(counts);active=[i for i,v in enumerate(counts) if v];b=[0]*s;L=0
 for i,j in zip(active,active[1:]):
  L+=counts[i];b[j]=b[i]+(j-i)*(2*L-1)
 big=max(b)+2*s*k+10
 for i in range(s):
  if not counts[i]:b[i]=big
 own=[i for i,v in enumerate(counts) for _ in range(v)]
 for l,i in enumerate(own):assert all(b[i]-2*i*l<b[j]-2*j*l for j in range(s) if i!=j)
 return np.array(b,dtype=np.int64),own

def block(s,h,k,B,p,rng,Y,Z,N,owner,theta,taus,lam,amp,active):
 """Same actual heads/tails used for exact limiting and actual nonzero-epsilon systems."""
 d=s-1;Q=N.shape[1];I=np.eye(h,dtype=np.int64)
 for tries in range(30):
  pairs=[randmat(rng,B,p) for _ in range(2*s)]
  P=np.array([a for a,b in pairs[:s]]);Pi=np.array([b for a,b in pairs[:s]])
  ZH=np.array([a for a,b in pairs[s:]]);Zi=np.array([b for a,b in pairs[s:]])
  U=rng.integers(p,size=(s,B,h),dtype=np.int64);V=rng.integers(p,size=(s,B,h),dtype=np.int64)
  limits=[];actual=[];mix=[];good=True
  for i in range(s):
   A=np.zeros((2*d*B,2*h*B),np.int64);L=A.copy();D=np.zeros((2*d*B,2*Q),np.int64);LD=D.copy();row=0
   # kappa values 1..B used in active collision limit
   kap=np.arange(1,B+1,dtype=np.int64)
   for j in range(s):
    if j==i:continue
    aa=Pi[i]@P[j]%p;bb=Zi[i]@ZH[j]%p
    for t in range(B):
     a=aa[:,t];b=bb[:,t];u=(U[j,t]-a@U[i])%p;v=(V[j,t]-b@V[i])%p;E=ev(u,v,N,p)
     av=(a[:,None]*v).ravel();bu=(b[:,None]*u).ravel();A[row]=np.r_[((-a*taus[i])[:,None]*v).ravel(),((-b*taus[i])[:,None]*u).ravel()]%p;A[row+1]=np.r_[av,bu]%p
     # actual scalar basis f0=F(1,1),f1=F(1,2); F(1,0)=2f0-f1, F(0,1)=f1-f0
     D[row]=np.r_[-2*E,E]%p;D[row+1]=np.r_[E,-E]%p
     if active:
      L[row]=np.r_[av,bu]%p;L[row+1]=np.r_[((a*kap)[:,None]*v).ravel(),((b*kap)[:,None]*u).ravel()]%p;LD[row+1,theta*Q:(theta+1)*Q]=E
     row+=2
   C=inv(A[:2*h*B],p)
   CL=inv(L[:2*h*B],p) if active else C
   if C is None or CL is None:good=False;break
   sol=C@D[:2*h*B]%p;actual.append((A[2*h*B:]@sol-D[2*h*B:])%p)
   sl=CL@LD[:2*h*B]%p if active else sol
   lim=(L[2*h*B:]@sl-LD[2*h*B:])%p if active else actual[-1]
   phi=sol[:h*B].reshape(B,h,2*Q);psi=sol[h*B:].reshape(B,h,2*Q);phl=sl[:h*B].reshape(B,h,2*Q);psl=sl[h*B:].reshape(B,h,2*Q)
   M=[];ML=[]
   for l in range(k):
    for t in range(B):
     a=Pi[i,:,t];b=Zi[i,:,t];v=Z[l];u=Y[l]
     ro=np.einsum('t,thn,h->n',(a*(lam[i,l]-taus[i]))%p,phi,v)%p
     co=np.einsum('t,thn,h->n',(b*(lam[i,l]-taus[i]))%p,psi,u)%p
     er=ev(a@U[i]%p,v,N,p);ec=ev(u,b@V[i]%p,N,p)
     ro-=np.r_[(2-lam[i,l])*er,(lam[i,l]-1)*er];co-=np.r_[(2-lam[i,l])*ec,(lam[i,l]-1)*ec]
     M.extend([amp[i,l]*ro%p,amp[i,l]*co%p])
     if active and l<len(owner) and owner[l]==i:
      ML.extend([np.einsum('t,thn,h->n',a,phl,v)%p,np.einsum('t,thn,h->n',b,psl,u)%p])
   if ML:lim=np.concatenate([lim,np.array(ML)])
   limits.append(lim);mix.append(np.array(M))
  if good:return limits,actual,mix,tries
 raise RuntimeError('strip invertibility')

def full_test(s,m,B,p):
 r,h,k,W,e,Q,A=parms(s,m);d=s-1;bound,q,F,T,H=cap(s,m,B);rng=np.random.default_rng(10000*s+m+p)
 slots=np.zeros((q,s),dtype=int);j=0
 for i,n in enumerate(T):
  for _ in range(n):slots[j%q,i]+=1;j+=1
 assert max(slots.sum(1))<=k
 core=np.array([1 if i<k else 0 for i in range(s)]);bc,oc=intervals(core,k);Y,Z,N=marks(h,k,p,rng)
 # Nonzero amplitudes from dynamic lower envelopes; actual slopes below are independent generic values.
 ex=bc[:,None]-2*np.arange(s)[:,None]*np.arange(k)[None,:];ex-=ex.min();lam=rng.integers(3,p,size=(s,k),dtype=np.int64)
 eps=2;am=np.array([[pow(eps,int(x),p) for x in row] for row in ex]);lim=[[] for _ in range(s)];act=[];retry=0
 plans=[(B,theta,counts,True) for counts in slots for theta in (0,1)]
 if F:plans.append((F,0,np.zeros(s,dtype=int),False))
 used=[set() for _ in range(s)]
 for width,theta,counts,active in plans:
  bb,own=intervals(counts,k);qexp=bc-bb;qexp+=int(ex.max()-qexp.min()+1)
  # Independent generic nonzero-slope test, not a replay of the one-parameter curve.
  # kappa=1..B in formal limit; actual test independent actual slopes if same theta duplicates.
  tau=np.array([rng.choice([j for j in range(p) if j not in used[i]],width,replace=False) for i in range(s)])
  for i in range(s):used[i].update(tau[i].tolist())
  L,P,M,rr=block(s,h,k,width,p,rng,Y,Z,N,own,theta,tau,lam,am,active);retry+=rr
  for i in range(s):
   lim[i].append(L[i]);row=np.zeros((len(P[i]),2*s*Q),np.int64);row[:,2*i*Q:2*(i+1)*Q]=P[i];act.append(row)
  act.append(np.concatenate(M,axis=1))
 for l,i in enumerate(oc):
  HH=arm(Y,Z,N,l,p);lim[i].append(np.c_[(2-lam[i,l])*HH,(lam[i,l]-1)*HH]%p)
  act.append(np.concatenate([am[j,l]*np.c_[(2-lam[j,l])*HH,(lam[j,l]-1)*HH]%p for j in range(s)],1))
 dl=sum(2*Q-rank(np.concatenate(x),p) for x in lim);da=2*s*Q-rank(np.concatenate(act),p)
 assert dl<=bound and da<=bound,(s,m,B,p,bound,dl,da)
 print('ACTUAL_AND_LIMIT',p,(2*s,m,m),'k,h',k,h,'bound',bound,'limit',dl,'actual',da,'strip_retries',retry,flush=True)

if __name__=='__main__':
 local_tests()
 for p in [1009,1013]:
  for s,m,B in [(7,14,2),(9,27,2),(11,26,3)]:full_test(s,m,B,p)
