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

def restrict(P):
 rng=np.random.default_rng(602);tests=literal=exact=0;cases=[0,0,0];retry=0
 for a,t in [(4,3),(5,3),(6,3),(5,4),(6,4),(5,5),(6,5),(5,6),(7,4)]:
  B=(a-1)*(t-1)
  for p in sorted({t,max(t,B-(t-1)),max(t,B-t),max(t,B-2*(t-1)),max(t,B-2*(t-1)-1)}):
   h=B+1-p;s,l=divmod(h,t-1)
   if not s:continue
   for u in [0,1,2]:
    b=p+u;d=a*t-p;D=p*h+d*u;DW=s*(b*t-p);D0=D-DW
    for tr in range(10):
     X=rng.integers(P,size=(p,a));Z=rng.integers(P,size=(p,t));V,N=normals(X,Z,P);V0,N0=normals(X[:,s:],Z,P)
     if V.shape!=(a*t,d) or any(H.shape!=(a*t,h) for H in N):continue
     if V0.shape!=((a-s)*t,d-s*t) or any(H.shape!=((a-s)*t,l) for H in N0):continue
     if rank(V[:s*t],P)!=s*t or any(rank(H[:s*t],P)!=s*(t-1) for H in N):continue
     break
    else:raise AssertionError(('factor selection',a,t,p,u,P))
    retry+=tr
    Bs=N+[V]*u;Bs0=N0+[V0]*u;Q=(DW+t-1)//t
    for it in range(8):
     DX=np.zeros((Q,a),np.int64);DX[:,:s]=rng.integers(P,size=(Q,s));DY=rng.integers(P,size=(Q,b));M=stack([ev(Bs,x,y,t,P) for x,y in zip(DX,DY)],D)
     if rank(M,P)==DW and rank(M[:(Q-1)*t],P)==(Q-1)*t:break
    else:raise AssertionError(('restricted',a,t,p,u,P))
    retry+=it;qs=sorted({0,1,max(0,D0//t-1),D0//t,(D0+t-1)//t});EX=rng.integers(P,size=(max(qs),a-s));EY=rng.integers(P,size=(max(qs),b));PX=np.pad(EX,((0,0),(s,0)))
    L=stack([ev(Bs0,x,y,t,P) for x,y in zip(EX,EY)],D0);LR=stack([ev(Bs,x,y,t,P) for x,y in zip(PX,EY)],D)
    for q in qs:
     r0=rank(L[:q*t],P);r=rank(np.vstack([M,LR[:q*t]]),P);assert r==DW+r0
     if l==0:assert r0==min(D0,t*q)
     if l==1 and (a-s,t)!=(3,3):assert r0==min(D0,t*q)
     if a*b*t<=350 and q in {0,qs[-1]}:
      J=jac(X,np.eye(b,dtype=np.int64)[:p],Z,np.vstack([DX,PX[:q]]),np.vstack([DY,EY[:q]]),P);assert rank(J,P)==a*b*t-D+r;literal+=1
     exact+=r==min(D,t*(Q+q))
    tests+=len(qs);cases[min(l,2)]+=1
 print('restriction',P,'setups',sum(cases),'remainders 0,1,>=2',cases,'reduced rank checks',tests,'literal Jacobians',literal,'expected-rank hits',exact,'retries',retry,flush=True)

def layer(a,t,u,P,seed):
 p=(a-2)*(t-1)+1;b=p+u;h=t-1;d=a*t-p;D=p*h+d*u;rng=np.random.default_rng(seed);X=rng.integers(P,size=(p,a));Z=rng.integers(P,size=(p,t));V,N=normals(X,Z,P)
 assert all(H.shape[1]==h for H in N) and V.shape[1]==d
 Bs=N+[V]*u;Q0,R2=divmod(d*u,t);EX=rng.integers(P,size=(Q0,a));EY=rng.integers(P,size=(Q0,u));A=stack([ev([V]*u,x,y,t,P) for x,y in zip(EX,EY)],d*u)
 assert rank(A,P)==Q0*t;Ker=null(A,P);star=rng.integers(P,size=a);ey=rng.integers(P,size=u)
 assert all(rank(ev([H],star,[1],t,P),P)==h for H in N);W=ev([V]*u,star,ey,t,P)@Ker%P;assert rank(W,P)==R2 and rank(Z,P)==t
 m=p%t;rem=[];rr=0
 if m:
  for j in range(p):
   if len(rem)==min(m,R2):break
   v=rank(Z[rem+[j]]@W%P,P)
   if v>rr:rem.append(j);rr=v
  assert len(rem)==min(m,R2)
  for j in range(p):
   if len(rem)==m:break
   if j not in rem and rank(Z[rem+[j]],P)>len(rem):rem.append(j)
  assert len(rem)==m
 other=[i for i in range(p) if i not in rem];groups=[other[i:i+t] for i in range(0,len(other),t)];assert all(rank(Z[g],P)==t for g in groups)
 if rem:groups.append(rem)
 DX=list(EX);DY=[np.r_[np.zeros(p,np.int64),y] for y in EY]
 for g in groups:
  for j in g[1:]:
   y=np.zeros(b,np.int64);y[g[0]]=1;y[j]=-1;DX.append(star);DY.append(y)
 R1=t-m if m else 0
 if R1 or R2:
  y=np.zeros(b,np.int64)
  if R1:y[rem[0]]=1
  if R2:y[p:]=ey
  DX.append(star);DY.append(y)
 if R1+R2>t:
  y=np.zeros(b,np.int64);y[rem[0]]=1;DX.append(star);DY.append(y)
 assert len(DX)==(D+t-1)//t;M=stack([ev(Bs,x,y,t,P) for x,y in zip(DX,DY)],D)
 for q in range(len(DX)+1):assert rank(M[:q*t],P)==min(D,t*q)
 checks=0
 for q in sorted({0,len(DX)//2,len(DX)-1,len(DX)}):
  J=jac(X,np.eye(b,dtype=np.int64)[:p],Z,DX[:q],DY[:q],P);assert rank(J,P)==a*b*t-max(0,D-t*q);checks+=1
 return len(DX)+1,checks,int(R1>0 and R2>0),int(R1+R2>t)
def layers(P):
 count=prefix=literal=both=carry=retry=0
 for a,t in [(3,3),(3,4),(4,3),(4,4),(4,5),(5,3),(5,4),(5,5),(6,4),(4,6),(7,3)]:
  for u in [0,1,2,3]:
   for k in range(12):
    try:out=layer(a,t,u,P,100+k);break
    except AssertionError:
     if k==11:raise
   retry+=k;count+=1;prefix+=out[0];literal+=out[1];both+=out[2];carry+=out[3]
 print('one-layer',P,'setups',count,'prefix checks',prefix,'literal Jacobians',literal,'both remainders',both,'two mixed steps',carry,'retries',retry,flush=True)

def multiple_bands(P):
 count=prefix=literal=divisible=retry=0
 for a,t,s in [(5,3,2),(6,3,2),(6,3,3),(6,4,2),(7,4,3),(6,5,2),(7,5,3),(5,2,2)]:
  p=(a-1-s)*(t-1)+1;h=s*(t-1);d=a*t-p
  for u in [0,1,2,3]:
   b=p+u;DN=p*h;DE=d*u;D=DN+DE;QN=(DN+t-1)//t;QE=(DE+t-1)//t
   for seed in range(10):
    rng=np.random.default_rng(300+seed);X=rng.integers(P,size=(p,a));Z=rng.integers(P,size=(p,t));V,N=normals(X,Z,P)
    if V.shape!=(a*t,d) or any(H.shape!=(a*t,h) or rank(H[:s*t],P)!=h for H in N):continue
    Bs=N+[V]*u;NX=np.zeros((QN,a),np.int64);NX[:,:s]=rng.integers(P,size=(QN,s));NY=np.zeros((QN,b),np.int64);NY[:,:p]=rng.integers(P,size=(QN,p));EX=rng.integers(P,size=(QE,a));EY=np.zeros((QE,b),np.int64);EY[:,p:]=rng.integers(P,size=(QE,u))
    RN=stack([ev(Bs,x,y,t,P) for x,y in zip(NX,NY)],D);RE=stack([ev(Bs,x,y,t,P) for x,y in zip(EX,EY)],D)
    if rank(RN,P)==DN and rank(RN[:(QN-1)*t],P)==(QN-1)*t and rank(RE,P)==DE and (not QE or rank(RE[:(QE-1)*t],P)==(QE-1)*t):break
   else:raise AssertionError(('multiple band',a,t,s,u,P))
   retry+=seed;count+=1
   if DN%t==0 or DE%t==0:
    if DN%t==0:DX=np.vstack([NX,EX]);DY=np.vstack([NY,EY]);R=np.vstack([RN,RE])
    else:DX=np.vstack([EX,NX]);DY=np.vstack([EY,NY]);R=np.vstack([RE,RN])
    assert len(DX)==(D+t-1)//t
    for q in range(len(DX)+1):assert rank(R[:q*t],P)==min(D,t*q);prefix+=1
    divisible+=1
   else:
    DX=np.vstack([NX,EX]);DY=np.vstack([NY,EY]);assert len(DX)<=(D+t-1)//t+1 and rank(np.vstack([RN,RE]),P)==D
   if a*b*t<=600:
    J=jac(X,np.eye(b,dtype=np.int64)[:p],Z,DX,DY,P);assert rank(J,P)==a*b*t;literal+=1
 print('multiple bands',P,'setups',count,'divisible',divisible,'prefix checks',prefix,'literal Jacobians',literal,'retries',retry,flush=True)

def global_tests(P):
 for a,t,L in [(4,3,4),(5,4,2),(4,4,4)]:
  p=(a-2)*(t-1)+1;d=a*t-p;c=t*L;b=p*(a+c-2)//d;r=p*L;assert b>=p and r*(a+b+c-2)==a*b*c
  for seed in range(6):
   rng=np.random.default_rng(seed);X=rng.integers(P,size=(r,a));Y=rng.integers(P,size=(r,b));Z=np.zeros((r,c),np.int64)
   for k in range(L):Z[k*p:(k+1)*p,k*t:(k+1)*t]=rng.integers(P,size=(p,t))
   J=jac(X,Y,Z,[],[],P);rr=rank(J,P)
   if rr==a*b*c:break
  assert rr==a*b*c;print('global',P,(a,b,c),'r',r,'rank',rr,'seed',seed,flush=True)
if __name__=='__main__':
 print('numpy',np.__version__,flush=True)
 for P in (1009,1013):restrict(P);layers(P);multiple_bands(P);global_tests(P)
 count=0
 for a in range(4,80,3):
  for n in range(100):
   t=a;k=1+3*n;L=1+k*(a-1);p=(a-2)*(a-1)+1;d=3*(a-1);c=a*L;num=p*(a+c-2);assert num%d==0;b=num//d;r=p*L
   assert b>=p and r*(a+b+c-2)==a*b*c and max(b,c)<(a-1)*(min(b,c)-1);count+=1
 print('family arithmetic',count,flush=True);print('ALL_CHECKS_PASSED',flush=True)
