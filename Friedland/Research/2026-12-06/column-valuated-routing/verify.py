from collections import Counter
import numpy as np

def rank(A,p):
 A=np.asarray(A,dtype=np.int64).copy()%p;m,n=A.shape;k=0
 for j in range(n):
  I=np.flatnonzero(A[k:,j])
  if not len(I):continue
  i=k+int(I[0]);A[[k,i]]=A[[i,k]];A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
  if k+1<m:A[k+1:]=(A[k+1:]-A[k+1:,j,None]*A[k])%p
  k+=1
  if k==m:break
 return k

def params(u,v,n):
 s=n+u+v-2;r=(n*u*v+s-1)//s;q,t=divmod(r,n);U,V=u-q,v-q;d=U*V-q*q-q*(n-2)-t
 return r,q,t,U,V,d

def plan(n,q,t,J):
 f=np.repeat(((np.arange(n)+1)%n)[None,:],q,axis=0);dest={}
 def match(slot,seen):
  h,j=slot;i=(h-1)%n
  for a in range(t,n):
   if a==i or a in seen:continue
   seen.add(a)
   if a not in dest or match(dest[a],seen):dest[a]=slot;return True
  return False
 for h in range(t):
  for j in J:assert match((h,j),set())
 for a,(h,j) in dest.items():f[j,(h-1)%n]=a
 assert all(f[j,i]!=i for j in range(q) for i in range(n))
 return f,dest

def row_test(u,v,n,q,t,J,p,rng):
 U,V=u-q,v-q;d=U*V-q*q-q*(n-2)-t;assert U>=q+1 and V>=q+1 and max(U,V)>=2*q and t>0 and d>0
 f,dest=plan(n,q,t,J);b=rng.integers(0,p,(q,n,U));c=rng.integers(0,p,(q,n,V));Y=rng.integers(0,p,(t,U));Z=rng.integers(0,p,(t,V))
 outer=lambda a,b:np.outer(a,b).ravel()%p
 rad=[outer(y,z) for y,z in zip(Y,Z)];W=sum(2*(q-1-j) for j in J);S=U+V-2;total=0
 for h in range(n):
  C=list(rad)
  for i in range(n):
   if i==h:continue
   B=b[:,i]-b[:,h];D=c[:,i]-c[:,h]
   C.extend(outer(B[j],D[j]) for j in range(q))
   for j in range(q):
    if f[j,i]==h:
     for k in range(j+1,q):C.extend((outer(B[j],D[k]),outer(B[k],D[j])))
  if h<t:
   C.extend(outer(e,Z[h]) for e in np.eye(U,dtype=np.int64));C.extend(outer(Y[h],e) for e in np.eye(V,dtype=np.int64))
   C.extend(outer(Y[h],e) for e in np.eye(V,dtype=np.int64))
  co=U*V-rank(C,p);pred=max(0,d+W-S) if h<t else max(0,d-(2*(q-1-dest[h][1]) if h in dest else 0))
  assert co==pred,(u,v,n,q,t,J,p,h,co,pred);total+=co
 return total,f,b,c,Y,Z

def jet_verify(n,q,f,b,c,p,rng):
 # independently check leading coefficient using truncated matrix conjugations
 order=np.array([rng.permutation(q) for i in range(n)]).T+q
 P=np.zeros((q,2*q,n,n),dtype=np.int64)
 for j in range(q):
  for i in range(n):P[j,order[j,i],f[j,i],i]=1
 B=np.zeros_like(P);C=np.zeros_like(P)
 for j in range(q):
  B[j,0]=np.diag(b[j,:,0]);C[j,0]=np.diag(c[j,:,0])
  for a in range(q,2*q):
   B[j,a]=(P[j,a]@B[j,0]-B[j,0]@P[j,a])%p;C[j,a]=(P[j,a]@C[j,0]-C[j,0]@P[j,a])%p
 cnt=0
 for j in range(q):
  for k in range(q):
   if j==k:continue
   for i in range(n):
    s=min(order[j,i],order[k,i]);win=j if order[j,i]<order[k,i] else k;h=f[win,i]
    for a in range(q,s+1):
     # [B_j,C_k], truncated ring (products of perturbations vanish)
     col=(B[j,0]@C[k,a]-C[k,a]@B[j,0]+B[j,a]@C[k,0]-C[k,0]@B[j,a])[:,i]%p
     exp=np.zeros(n,dtype=np.int64)
     if a==s:exp[h]=(1 if win==j else -1)*int(b[j,i,0]-b[j,h,0])*int(c[k,i,0]-c[k,h,0])%p
     assert np.array_equal(col,exp),(j,k,i,a,col,exp)
    cnt+=1
 return cnt

def literal(u,v,n,q,t,co,f,b,c,Y,Z,p):
 U,V=u-q,v-q;eye=np.eye(n,dtype=np.int64);marks=[]
 for j in range(q):
  T=eye.copy();T[f[j],np.arange(n)]=(T[f[j],np.arange(n)]+pow(2,q+j,p))%p
  if rank(T,p)!=n:return None
  for i in range(n):marks.append((T[:,i],np.r_[np.eye(q,dtype=np.int64)[j],b[j,i]],np.r_[np.eye(q,dtype=np.int64)[j],c[j,i]]))
 for h in range(t):marks.append((eye[h],np.r_[np.zeros(q,dtype=np.int64),Y[h]],np.r_[np.zeros(q,dtype=np.int64),Z[h]]))
 cols=[];tri=lambda a,b,c:(a[:,None,None]*b[None,:,None]*c[None,None,:]).ravel()%p
 for a,b,c in marks:
  cols.extend(tri(x,b,c) for x in eye);cols.extend(tri(a,x,c) for x in np.eye(u,dtype=np.int64));cols.extend(tri(a,b,x) for x in np.eye(v,dtype=np.int64))
 return n*u*v-rank(cols,p),co

def main():
 rng=np.random.default_rng(20261206);configs=[]
 for u in range(5,12):
  for v in range(u,23):
   for n in range(v,min(30,(u-1)*(v-1))+1):
    r,q,t,U,V,d=params(u,v,n)
    if q>=2 and t>0 and d>0 and U>=q+1 and V>=q+1 and max(U,V)>=2*q and n-t>=2:
     m=min(q-1,(n-t)//t,n-t-1)
     if m:configs.append((u,v,n,q,t,tuple(range(q-1-m,q-1))))
 suite=[configs[i] for i in rng.choice(len(configs),12,replace=False)]+[(9,36,36,4,4,(0,1,2))]
 for n,u,v,q,t,J in [(6,7,9,2,1,(0,)),(7,8,9,3,1,(0,1)),(8,9,12,3,2,(1,)),(9,9,12,4,1,(0,1,2))]:
  if (u-q)*(v-q)-q*q-q*(n-2)-t>0 and max(u-q,v-q)>=2*q:suite.append((u,v,n,q,t,J))
 for p in (10007,10009):
  cnt=Counter()
  for u,v,n,q,t,J in suite:
   co,f,b,c,Y,Z=row_test(u,v,n,q,t,J,p,rng);cnt['row_configurations']+=1;cnt['rows']+=n
   if n<=10:cnt['jet_columns']+=jet_verify(n,q,f,b,c,p,rng)
   if (u,v,n)==(9,36,36):print('example',p,(u,v,n),'corank',co,flush=True)
   if n*u*v<=500:
    a=literal(u,v,n,q,t,co,f,b,c,Y,Z,p)
    if a is None:cnt['literal_singular_skips']+=1
    else:cnt['literal_tests']+=1;cnt['literal_met']+=a[0]<=a[1];cnt['literal_full']+=a[0]==0
    if a is not None and a[0]>a[1]:print('literal special rank below bound',p,(u,v,n),a)
  print('GF',p,dict(cnt),flush=True)
 cnt=Counter();ex=[]
 for u in range(3,36):
  for v in range(u,61):
   for n in range(v,min(130,(u-1)*(v-1))+1):
    r,q,t,U,V,d=params(u,v,n)
    if d<=0 or t==0:continue
    cnt['positive_remainder']+=1;cnt['onehot_budget_impossible']+=n*d>t*(U+V-2);cnt['parity_impossible']+=n*d+(n-t)*(d%2)>t*(U+V-2)
    if t==1:cnt['t1']+=1;assert d==1 and n*d+n-t>t*(U+V-2)
    if not(0<t<n/2 and q>=2 and U>=q+1 and V>=q+1 and max(U,V)>=2*q and d<=U+V-2):continue
    cnt['packet_eligible']+=1
    m=min(q-1,(n-t)//t,n-t-1);cap=U+V-2-d;dp={(0,0):0}
    for w in range(2,2*q,2):
     for (k,c),g in list(dp.items()):
      if k<m and c+w<=cap:dp[k+1,c+w]=max(dp.get((k+1,c+w),-1),g+min(w,d))
    gain=t*max(dp.values());prior=t*min((min(n,U+V-2*q)-1)*d,2*q)
    if gain>prior:cnt['better_than_common_cluster_gain']+=1
 print('integer audit',dict(cnt),flush=True)
if __name__=='__main__':main()
