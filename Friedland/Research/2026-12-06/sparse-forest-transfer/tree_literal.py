"""Tree-message exactness, and independent original Jacobian using sparse repaired coefficients."""
from path_verify import *
from repair import shared_path

def tree_corank(E,X,p):
 n,t,d,s=E.shape
 private=[[] for _ in range(t)];edges={};adj=[[] for _ in range(t)]
 for h in range(n):
  a=list(np.flatnonzero(X[h]));assert 1<=len(a)<=2
  if len(a)==1:private[a[0]].append(h)
  else:edges.setdefault(tuple(a),[]).append(h)
 for (a,b),rows in edges.items():adj[a].append(b);adj[b].append(a)
 seen=set()
 def mapped(a,rows):return (E[rows,a]*X[rows,a,None,None]%p).reshape(-1,s).T
 def visit(a,parent):
  assert a not in seen;seen.add(a)
  A=[mapped(a,private[a])];loss=0
  for b in adj[a]:
   if b==parent:continue
   V,k=visit(b,a);loss+=k
   A.append(mapped(a,edges[tuple(sorted((a,b)))])@V.T%p)
  A=np.hstack(A);loss+=A.shape[1]-rank(A,p)
  if parent is None:return np.zeros((0,0),np.int64),loss
  B=mapped(a,edges[tuple(sorted((a,parent)))])
  V=null(null(A.T,p)@B%p,p)
  return V,loss
 out=0
 for a in range(t):
  if a not in seen:_,k=visit(a,None);out+=k
 return out

def literal(B,C,Y,Z,X,p):
 q,n,U=B.shape;V=C.shape[-1];u=U+q;v=V+q
 I=np.eye(n,dtype=np.int64);P=np.roll(I,1,axis=0);Eu=np.eye(u,dtype=np.int64);Ev=np.eye(v,dtype=np.int64);Eq=np.eye(q,dtype=np.int64)
 J=[]
 def add(x,y,z):
  J.extend(np.einsum('si,j,k->sijk',I,y,z).reshape(n,-1)%p)
  J.extend(np.einsum('i,sj,k->sijk',x,Eu,z).reshape(u,-1)%p)
  J.extend(np.einsum('i,j,sk->sijk',x,y,Ev).reshape(v,-1)%p)
 for j in range(q):
  T=(I+2*j*P)%p;assert rank(T,p)==n
  for h in range(n):add(T[:,h],np.r_[Eq[j],B[j,h]],np.r_[Eq[j],C[j,h]])
 for a in range(len(Y)):add(X[:,a],Y[a],Z[a])
 return rank(np.array(J),p)

def repair(E,X,p):
 n,t,d,s=E.shape;X=X.copy();added=0
 while True:
  M=matrix(E,X,p);K=null(M.T,p);L=null(M,p)
  if len(K)==0:return X,added
  pos=None;best=0
  for h,a in zip(*np.where(X==0)):
   J=K[:,h*d:(h+1)*d]@E[h,a]@L[:,a*s:(a+1)*s].T%p;rj=rank(J,p)
   if rj>best:best=rj;pos=(h,a)
   if best==len(K):break
  if pos is None:return X,added
  h,a=pos
  for w in (1,2,3,5,7):
   X[h,a]=w
   if n*d-rank(matrix(E,X,p),p)<len(K):added+=1;break
  else:X[h,a]=0;return X,added

def main():
 rng=np.random.default_rng(2026120620)
 for p in (1009,1013):
  for _ in range(100):
   t=int(rng.integers(2,8));n=int(rng.integers(t,3*t));d=int(rng.integers(1,5));s=int(rng.integers(1,10));E=rng.integers(0,p,(n,t,d,s));X=np.zeros((n,t),np.int64)
   edges=[(int(rng.integers(0,a)),a) for a in range(1,t)]
   for h in range(n):
    a=edges[int(rng.integers(0,len(edges)))] if rng.random()<.7 else [int(rng.integers(0,t))]
    X[h,list(a)]=rng.integers(1,p,len(a))
   assert tree_corank(E,X,p)==n*d-rank(matrix(E,X,p),p)
  print('abstract forest recursion',p,100,'PASS',flush=True)
  for n,u,v,q,t,d in [(11,6,7,1,10,10),(15,6,9,1,14,12),(7,5,6,2,2,2)]:
   # last tuple must satisfy exact corank, otherwise replace d,t by actual expected values
   S=u+v-2;r=(n*u*v+n+S-1)//(n+S);q,t=divmod(r,n);d=u*v-q*(n+S)-t
   if t<2 or d<=0:continue
   B=rng.integers(0,p,(q,n,u-q));C=rng.integers(0,p,(q,n,v-q));Y=rng.integers(0,p,(t,u));Z=rng.integers(0,p,(t,v));E=blocks(B,C,Y,Z,p);assert E.shape[2]==d
   X=(alloc(n,t,d)>0).astype(int);old=tree_corank(E,X,p);assert old==n*d-rank(matrix(E,X,p),p)
   X2=shared_path(n,t);assert tree_corank(E,X2,p)==n*d-rank(matrix(E,X2,p),p)
   X3,a=repair(E,X,p);new=n*d-rank(matrix(E,X3,p),p);R=literal(B,C,Y,Z,X3,p);assert R>=n*u*v-new
   print('literal',p,(u,v,n),'r',r,'path_delta',old,'repair_delta',new,'add',a,'original rank',R,'of',n*u*v,flush=True)
if __name__=='__main__':main()
