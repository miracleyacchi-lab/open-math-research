import numpy as np
from numba import njit

@njit
def rref(M,P):
 M=M.copy()%P;m,n=M.shape;r=0;pv=np.empty(min(m,n),np.int64)
 for j in range(n):
  i=r
  while i<m and M[i,j]==0:i+=1
  if i==m:continue
  for k in range(n):
   v=M[i,k];M[i,k]=M[r,k];M[r,k]=v
  x=M[r,j];inv=1;e=P-2
  while e:
   if e%2:inv=inv*x%P
   x=x*x%P;e//=2
  for k in range(j,n):M[r,k]=M[r,k]*inv%P
  for i in range(m):
   if i!=r:
    v=M[i,j]
    if v:
     for k in range(j,n):M[i,k]=(M[i,k]-v*M[r,k])%P
  pv[r]=j;r+=1
  if r==m:break
 return M,pv[:r]
def rank(M,P):return len(rref(np.asarray(M,np.int64),P)[1])
def null(M,P):
 A,pv=rref(np.asarray(M,np.int64),P);n=A.shape[1];free=[i for i in range(n) if i not in pv];N=np.zeros((n,len(free)),np.int64)
 N[free,range(len(free))]=1;N[pv,:]=-A[:len(pv),free]%P
 assert not np.any(np.asarray(M)@N%P)
 return N

def normals(X,Z,P):
 p,a=X.shape;t=Z.shape[1];E=np.array([np.outer(x,z).ravel() for x,z in zip(X,Z)]);I=np.eye(a,dtype=np.int64);J=np.eye(t,dtype=np.int64)
 return null(E,P),[null(np.vstack([E,[np.outer(x,e).ravel() for e in J],[np.outer(e,z).ravel() for e in I]]),P) for x,z in zip(X,Z)]
def ev(B,x,y,t,P):
 return np.hstack([y[i]*np.einsum('a,atk->tk',x,H.reshape(len(x),t,H.shape[1])) for i,H in enumerate(B)])%P if B else np.zeros((t,0),np.int64)
def stack(rows,D):return np.vstack(rows) if len(rows) else np.zeros((0,D),np.int64)
def jac(X,Y,Z,DX,DY,P):
 a=X.shape[1];b=Y.shape[1];t=Z.shape[1];I=np.eye(a,dtype=np.int64);J=np.eye(b,dtype=np.int64);K=np.eye(t,dtype=np.int64);C=[]
 for x,y,z in zip(X,Y,Z):C.extend([np.einsum('ai,b,t->abti',I,y,z).reshape(a*b*t,a),np.einsum('a,bi,t->abti',x,J,z).reshape(a*b*t,b),np.einsum('a,b,ti->abti',x,y,K).reshape(a*b*t,t)])
 for x,y in zip(DX,DY):C.append(np.einsum('a,b,ti->abti',x,y,K).reshape(a*b*t,t))
 return np.column_stack(C)%P


def evaluated(N,star,t,P):
 return [np.einsum('a,ath->th',star,H.reshape(len(star),t,H.shape[1]))%P for H in N]
def reduced(S,Y,t,P):
 D=sum(H.shape[1] for H in S)
 return stack([np.hstack([int(y)*H%P for y,H in zip(row,S)]) for row in Y],D)
def nested_y(h,t,rng,P):
 Y=np.zeros((h,t),np.int64)
 for j in range(h):Y[j,:2*j+3]=rng.integers(1,P,2*j+3)
 return Y

def base(P):
 X=np.array([[2,1,2,1],[1,0,1,1],[1,2,0,0],[2,1,0,1],[0,1,2,2],[1,2,0,1]],np.int64)[:,[0,1,3,2]]
 Z=np.array([[2,1,1],[0,2,1],[2,2,2],[1,2,0],[2,2,1],[2,0,2]],np.int64)
 star=np.eye(4,dtype=np.int64)[2];V,N=normals(X,Z,P);S=evaluated(N,star,3,P)
 assert V.shape==(12,6) and all(H.shape==(12,1) for H in N)
 M=reduced(S[:3],np.ones((1,3),np.int64),3,P);assert rank(M,P)==rank(M.T,P)==3
 J=jac(X,np.eye(6,dtype=np.int64),Z,[star],[np.array([1,1,1,0,0,0])],P)
 assert rank(J,P)==69
 print('base',P,'reduced rank',rank(M,P),'literal rank',rank(J,P),'matrix',M.tolist(),flush=True)

def old_W(X,Z,j,z0,P):
 n=Z.shape[1];I=np.eye(4,dtype=np.int64);J=np.eye(n,dtype=np.int64)
 E=np.array([np.outer(x,z).ravel() for x,z in zip(X,Z)])
 return null(np.vstack([E,[np.outer(I[j],e).ravel() for e in J],np.outer(I[3],z0).ravel()]),P)

def inductive(h,P,rng):
 n=2*h-1;t=n+2;h0=h-1;p0=5*h-4;p=p0+5;I=np.eye(4,dtype=np.int64);star=I[2];E=np.eye(t,dtype=np.int64)
 for attempt in range(30):
  X=rng.integers(1,P,(p0,4));Z=rng.integers(1,P,(p0,n));Y0=nested_y(h0,n,rng,P);V,N=normals(X,Z,P)
  if V.shape!=(4*n,4*n-p0) or any(H.shape!=(4*n,h0) for H in N):continue
  S0=evaluated(N[:n],star,n,P)
  if rank(reduced(S0,Y0,n,P),P)!=n*h0:continue
  z01,z02,zm=rng.integers(1,P,(3,n));xm=rng.integers(1,P,4)
  W1=old_W(X,Z,0,z01,P);W2=old_W(X,Z,1,z02,P)
  if W1.shape!=(4*n,h) or W2.shape!=(4*n,h):continue
  W=evaluated([W1,W2],star,n,P)
  if any(rank(A,P)!=h for A in W) or rank(np.hstack(W),P)!=n:continue
  Xnew=np.vstack([X[:n],I[0],I[1],X[n:],I[3],I[3],xm]);Zpad=np.pad(Z,((0,0),(0,2)))
  Znew=np.vstack([Zpad[:n],E[-2],E[-1],Zpad[n:],np.r_[z01,1,0],np.r_[z02,0,1],np.r_[zm,1,1]])%P
  assert Xnew.shape==(p,4) and Znew.shape==(p,t)
  V2,N2=normals(Xnew,Znew,P)
  if V2.shape!=(4*t,4*t-p) or any(H.shape!=(4*t,h) for H in N2[:t]):continue
  S=evaluated(N2[:t],star,t,P)
  if any(rank(A,P)!=h for A in S):continue
  vec=[]
  for i,H in enumerate(N2[:n]):
   R=H.reshape(4,t,h)[:,:n,:].reshape(4*n,h)
   assert rank(np.hstack([R,N[i]]),P)==h0 and rank(R,P)==h0
   ker=null(R,P);evect=S[i]@ker%P
   assert evect.shape==(t,1) and not np.any(evect[:n])
   vec.append(evect[n:,0])
  if any(rank(np.stack([vec[i],vec[j]]),P)!=2 for i in range(n) for j in range(i)):continue
  cross=np.vstack([np.array(vec).T*y for y in Y0])%P
  if any(rank(np.delete(cross,j,axis=1),P)!=n-1 for j in range(n)):continue
  pair=np.hstack(S[n:t]);plane=np.eye(t,dtype=np.int64)[:,-2:]
  if rank(pair,P)!=2*h or rank(np.hstack([pair,plane]),P)!=t:continue
  top=np.pad(Y0,((0,0),(0,2)));Mtop=reduced(S,top,t,P);assert rank(Mtop,P)==t*h0
  for i in range(n):
   y=np.zeros(t,np.int64);y[i]=1;y[n:]=1
   Y=np.vstack([top,y]);M=reduced(S,Y,t,P)
   if rank(M,P)==t*h:break
  else:raise AssertionError(('last row',P,h))
  assert all(not np.any(Y[j,2*j+3:]) for j in range(h))
  assert rank(M.T,P)==t*h
  literal=0
  if 4*p*t<=500:
   YY=np.pad(Y,((0,0),(0,p-t)));J=jac(Xnew,np.eye(p,dtype=np.int64),Znew,[star]*h,YY,P)
   assert rank(J,P)==4*p*t-sum(H.shape[1] for H in N2)+t*h;literal=1
  return attempt,literal
 raise AssertionError(('selection',P,h))

def generic_batches(a,h,P,rng):
 t=2*h+1;p=(a-1)*(t-1)+1-h;D=p*h;star=np.eye(a,dtype=np.int64)[2]
 for attempt in range(20):
  X=rng.integers(1,P,(p,a));Z=rng.integers(1,P,(p,t));V,N=normals(X,Z,P)
  if any(H.shape!=(a*t,h) for H in N):continue
  S=evaluated(N,star,t,P)
  if any(rank(H,P)!=h for H in S):continue
  m,s=divmod(p,t);Y=[];good=True
  for g in range(m):
   y=nested_y(h,t,rng,P)
   if rank(reduced(S[g*t:(g+1)*t],y,t,P),P)!=t*h:good=False;break
   Y.extend(np.pad(y,((0,0),(g*t,p-(g+1)*t))))
  if not good:continue
  q0=s*h//t
  if q0:
   y=nested_y(q0,s,rng,P)
   if rank(reduced(S[m*t:],y,t,P),P)!=t*q0:continue
   floor=Y+list(np.pad(y,((0,0),(m*t,0))))
  else:floor=Y.copy()
  ceil=Y.copy()
  for j in range(m*t,p,2):
   z=np.zeros(p,np.int64);z[j:min(j+2,p)]=1
   if rank(np.hstack(S[j:min(j+2,p)]),P)!=min(2,p-j)*h:good=False;break
   ceil.append(z)
  if not good:continue
  break
 else:raise AssertionError(('generic batch selection',a,h,P))
 assert len(floor)==D//t and len(ceil)==(D+t-1)//t
 floor=np.array(floor,np.int64).reshape(-1,p);ceil=np.array(ceil,np.int64).reshape(-1,p)
 F=reduced(S,floor,t,P);C=reduced(S,ceil,t,P)
 assert rank(F,P)==len(floor)*t and rank(C,P)==D
 for q in range(len(floor)+1):assert rank(F[:q*t],P)==q*t
 literal=0
 if a*p*t<=500:
  for YY,target in [(floor,len(floor)*t),(ceil,D)]:
   J=jac(X,np.eye(p,dtype=np.int64),Z,[star]*len(YY),YY,P)
   assert rank(J,P)==a*p*t-D+target;literal+=1
 return len(floor)+2,literal,attempt

def globals_(P,rng):
 h=2;t=2*h+1;a=h+3;L=3;p=(h+1)*t;c=t*L;b=(h+1)*(h+1+c)//2;r=p*L
 assert r*(a+b+c-2)==a*b*c
 for attempt in range(5):
  X=rng.integers(1,P,(r,a));Y=rng.integers(1,P,(r,b));Z=np.zeros((r,c),np.int64)
  for g in range(L):Z[g*p:(g+1)*p,g*t:(g+1)*t]=rng.integers(1,P,(p,t))
  ranks=[]
  for g in range(L):
   ids=np.arange(g*p,(g+1)*p);dummy=np.r_[np.arange(g*p),np.arange((g+1)*p,r)]
   J=jac(X[ids],Y[ids],Z[ids,g*t:(g+1)*t],X[dummy],Y[dummy],P);ranks.append(rank(J,P))
  if all(k==a*b*t for k in ranks):break
 else:raise AssertionError(('global',P,ranks))
 print('global common pairs',P,(a,b,c,r),'local ranks',ranks,'retries',attempt,flush=True)

def preliminary_obstruction(P,rng):
 count=0;hist={}
 for h in range(1,7):
  t=2*h+1;p=3*h+1
  for _ in range(3):
   X=rng.integers(1,P,(p,3));Z=rng.integers(1,P,(p,t));V,N=normals(X,Z,P)
   if any(H.shape!=(3*t,h) for H in N):continue
   Y=rng.integers(1,P,(h,t));XX=rng.integers(1,P,(h,3))
   M=stack([ev(N[:t],x,y,t,P) for x,y in zip(XX,Y)],t*h)
   deficit=t*h-rank(M,P);hist[deficit]=hist.get(deficit,0)+1;count+=1
 print('a=3 exploratory variable-X',P,'count',count,'defect histogram',hist,flush=True)

if __name__=='__main__':
 import sys
 print('numpy',np.__version__,flush=True)
 for P in (1009,1013):
  rng=np.random.default_rng(2603);base(P);preliminary_obstruction(P,rng)
  retries=literal=0
  for h in range(2,9):
   k,l=inductive(h,P,rng);retries+=k;literal+=l
   print('constructed induction',P,'h',h,'rank',h*(2*h+1),'retries',k,'literal',l,flush=True)
  print('inductive total',P,7,'literal',literal,'retries',retries,flush=True)
  count=prefix=literal=retries=0
  for a in range(4,8):
   for h in range(1,6):
    z=generic_batches(a,h,P,rng);count+=1;prefix+=z[0];literal+=z[1];retries+=z[2]
  print('all p odd band',P,'setups',count,'rank checks',prefix,'literal',literal,'retries',retries,flush=True)
  if '--skip-global' not in sys.argv:globals_(P,rng)
 count=0
 for h in range(2,150):
  for L in range(2,150):
   t=2*h+1;a=h+3;p=(h+1)*t;c=t*L;r=p*L;num=(h+1)*(h+1+c)
   if num%2:continue
   b=num//2
   assert p==(a-1)*(t-1)+1-h and b>=p and a<=c<=b and b<(a-1)*(c-1)
   assert r*(a+b+c-2)==a*b*c and (p*h+(a*t-p)*(b-p))==t*(r-p)
   assert t%h and t%(t-h);count+=1
 print('family arithmetic',count,flush=True)
 print('ALL_CHECKS_PASSED',flush=True)
