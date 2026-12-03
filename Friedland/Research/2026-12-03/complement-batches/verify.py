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

def selected_witness(a,t,h,s,P):
 k=t-h; rng=np.random.default_rng(100+a*1000+t*100+h*10+s); E=np.eye(t,dtype=np.int64); I=np.eye(a,dtype=np.int64)
 p=(a-1)*(t-1)+1-h
 vbase=np.r_[np.ones(s,dtype=np.int64),np.full(t-s,2,dtype=np.int64)]
 f=np.arange(1,t+1,dtype=np.int64); G=np.zeros((k-1,t),np.int64); groups=[]
 for l in range(k-1):
  J=list(range(s+l*s,min(t,s+(l+1)*s)));groups.append(J);G[l,J]=1
 for eta in range(1,100):
  v=(vbase+eta*np.arange(1,t+1))%P; w=v*f%P
  if len(set(v))!=t or 0 in v:continue
  C=np.zeros((t,t),np.int64)
  for i in range(t):
   for j in range(t):
    if i!=j:C[i,j]=int((v[j]-v[i])%P)*pow(int(v[i]*v[j]*(f[j]-f[i])%P),-1,P)%P
  if all(not J or rank(C[:s,J],P)==len(J) for J in groups):break
 else:raise AssertionError('Cauchy rank')
 for tr in range(15):
  g=G.copy() if tr==0 else (G+tr*rng.integers(P,size=G.shape))%P
  if rank(g,P)!=k-1:continue
  if any(rank(np.vstack([g,E[i]]),P)!=k for i in range(s)):continue
  T=[]
  for i in range(s):T.extend([E[i],*(g*C[i])])
  if rank(np.array(T),P)==min(t,k*s):break
 else:raise AssertionError(('g selection',a,t,h,s,P))
 X=[];Z=[]
 for j in range(t):X.append(w[j]*I[0]+v[j]*I[-2]+I[-1]);Z.append(E[j])
 for l in range(a-3):
  for j in range(t-1):X.append(I[l+1]);Z.append(E[j]-E[-1])
 for z in g:X.append(I[0]);Z.append(z)
 X=np.array(X)%P;Z=np.array(Z)%P;assert len(X)==p
 F=np.array([np.outer(x,z).ravel() for x,z in zip(X,Z)])
 M=[]
 for i in range(s):
  H=null(np.vstack([F,[np.outer(X[i],e).ravel() for e in E],[np.outer(e,Z[i]).ravel() for e in I]]),P)
  assert H.shape==(a*t,h),(a,t,h,s,i,H.shape)
  S=H.reshape(a,t,h)[-1]
  assert rank(S,P)==h
  T=np.vstack([E[i],g*C[i]])
  assert rank(T,P)==k and not np.any(T@S%P)
  M.append(null(S.T,P).T)
 assert rank(np.vstack(M),P)==min(t,k*s)
 return tr

def balanced(p,t,k,q):
 if q>=p:return 0
 g=p-q;m,r=divmod(p,g)
 return (g-r)*max(0,t-k*m)+r*max(0,t-k*(m+1))

def equalities(p,q):
 I=np.eye(p,dtype=np.int64)
 if q>=p:return I
 g=p-q;m,r=divmod(p,g);rows=[];pos=0
 for size in [m]*(g-r)+[m+1]*r:
  for j in range(pos+1,pos+size):rows.append(I[j]-I[pos])
  pos+=size
 return np.array(rows,np.int64).reshape(q,p)

def generic_case(a,t,h,P,seed=701):
 p=(a-1)*(t-1)+1-h;k=t-h;D=p*h;rng=np.random.default_rng(seed)
 for trial in range(12):
  X=rng.integers(P,size=(p,a));Z=rng.integers(P,size=(p,t));star=rng.integers(P,size=a);V,N=normals(X,Z,P)
  if V.shape!=(a*t,a*t-p) or any(H.shape!=(a*t,h) for H in N):continue
  S=[np.einsum('a,ath->th',star,H.reshape(a,t,h))%P for H in N]
  if any(rank(H,P)!=h for H in S):continue
  T=[null(H.T,P).T for H in S];good=True
  for s in range(1,min(p,t)+1):
   for start in [0,p-s]:
    if rank(np.vstack(T[start:start+s]),P)!=min(t,k*s):good=False;break
  if not good:continue
  for q in range(p):
   g=p-q;m,r=divmod(p,g);pos=0
   for size in [m]*(g-r)+[m+1]*r:
    if rank(np.vstack(T[pos:pos+size]),P)!=min(t,k*size):good=False;break
    pos+=size
   if not good:break
  if good:break
 else:raise AssertionError(('generic',a,t,h,P))
 eq=lit=0
 for q in range(p+1):
  Y=equalities(p,q);M=stack([ev(N,star,y,t,P) for y in Y],D)
  delta=balanced(p,t,k,q)
  assert rank(M,P)==D-delta,(a,t,h,q,P)
  assert delta>=max(0,D-t*q)
  if delta==max(0,D-t*q):eq+=1
  if t%k==0:assert delta==max(0,D-t*q)
  if a==3 and t>=5 and t%2 and h==t-2:assert delta==max(0,D-t*q)
  if a*p*t<=300 and q in {0,D//t,(D+t-1)//t,p}:
   J=jac(X,np.eye(p,dtype=np.int64),Z,[star]*len(Y),Y,P)
   assert rank(J,P)==a*p*t-delta;lit+=1
 return p+1,eq,lit,trial

def globals_(P):
 for m,k,L in [(3,2,3),(4,2,2)]:
  a=k+2;t=m*k;p=m*k*k; b=k*k*(1+m*L)//2;c=t*L;r=p*L
  assert r*(a+b+c-2)==a*b*c and t*r+p*(a+b-2)==a*b*t
  rng=np.random.default_rng(901);X=rng.integers(P,size=(r,a));Y=rng.integers(P,size=(r,b));Z=np.zeros((r,c),np.int64)
  for g in range(L):Z[g*p:(g+1)*p,g*t:(g+1)*t]=rng.integers(P,size=(p,t))
  ranks=[]
  for g in range(L):
   inds=np.arange(g*p,(g+1)*p);dummy=np.r_[np.arange(g*p),np.arange((g+1)*p,r)]
   J=jac(X[inds],Y[inds],Z[inds,g*t:(g+1)*t],X[dummy],Y[dummy],P);rr=rank(J,P);assert rr==a*b*t,(a,b,c,g,rr);ranks.append(rr)
  print('global',P,(a,b,c,r),'local ranks',ranks,'dense',False,flush=True)

def main():
 print('numpy',np.__version__,flush=True)
 for P in (1009,1013):
  count=retry=0
  for a in (3,4):
   for t in range(3,9):
    for h in range(1,t):
     for s in range(1,t+1):
      retry+=selected_witness(a,t,h,s,P);count+=1
  print('complement Cauchy actual witnesses',P,count,'perturbation increments',retry,flush=True)
  count=tests=eq=lit=retry=0
  for a,t in [(3,3),(3,4),(3,5),(3,7),(3,9),(4,4),(4,6),(4,8),(5,5),(5,6),(6,4)]:
   for h in range(1,t):
    out=generic_case(a,t,h,P);count+=1;tests+=out[0];eq+=out[1];lit+=out[2];retry+=out[3]
  print('generic balanced',P,'setups',count,'all q',tests,'expected rank hits',eq,'literal',lit,'retries',retry,flush=True)
  globals_(P)
 count=0
 for m in range(3,30):
  for k in range(2,30):
   for L in range(2,40):
    if k%2 and (1+m*L)%2:continue
    a=k+2;t=m*k;h=(m-1)*k;p=m*k*k;d=a*t-p;b=k*k*(1+m*L)//2;c=t*L;r=p*L
    assert p==(a-1)*(t-1)+1-h and d==2*t and t%(t-h)==0 and t%h!=0
    assert b>=p and a<=c<=b and b<(a-1)*(c-1)
    assert r*(a+b+c-2)==a*b*c and r-p==(p*h+d*(b-p))//t and (p*h)%t==0
    count+=1
 print('family arithmetic',count,flush=True)
 print('ALL_CHECKS_PASSED',flush=True)
if __name__=='__main__':main()
