"""Actual Segre-normal reconstructions and a shared-mark global diagnostic."""
from verify_general import *
from math import gcd


def actual_normals(X,Z,P,selected=None):
 p,a=X.shape;t=Z.shape[1];I=np.eye(a,dtype=np.int64);J=np.eye(t,dtype=np.int64)
 E=np.array([np.outer(x,z).ravel() for x,z in zip(X,Z)],np.int64)%P
 V=null(E,P);N=[]
 for i in (range(p) if selected is None else selected):
  N.append(null(np.vstack([E,[np.outer(X[i],e).ravel() for e in J],[np.outer(e,Z[i]).ravel() for e in I]]),P))
 return V,N

def evals(N,star,t,P):
 return [np.einsum('a,atk->tk',star,B.reshape(len(star),t,B.shape[1]))%P for B in N]

def jac(X,Y,Z,DX,DY,P):
 a=X.shape[1];b=Y.shape[1];t=Z.shape[1];I=np.eye(a,dtype=np.int64);J=np.eye(b,dtype=np.int64);K=np.eye(t,dtype=np.int64);C=[]
 for x,y,z in zip(X,Y,Z):C.extend([np.einsum('ai,b,t->abti',I,y,z).reshape(a*b*t,a),np.einsum('a,bi,t->abti',x,J,z).reshape(a*b*t,b),np.einsum('a,b,ti->abti',x,y,K).reshape(a*b*t,t)])
 for x,y in zip(DX,DY):C.append(np.einsum('a,b,ti->abti',x,y,K).reshape(a*b*t,t))
 return np.column_stack(C)%P

def normal_reconstruction(a,data,P):
 s,f,U,Y=data;t,h=U.shape;e=np.eye(a,dtype=np.int64);Z0=np.eye(t,dtype=np.int64);one=np.ones(t,np.int64)
 shift=next(j for j in range(P) if not np.any((s+j)%P==0));s=(s+shift)%P
 v=np.array([inv(x,P) for x in s],np.int64);w=v*f%P
 X=[w[i]*e[0]+v[i]*e[a-2]+e[a-1] for i in range(t)];Z=list(Z0)
 for z in null(np.column_stack([one,U]).T,P).T:X.append(e[0]);Z.append(z)
 for l in range(1,a-2):
  for z in null(one.reshape(1,-1),P).T:X.append(e[l]);Z.append(z)
 X=np.array(X)%P;Z=np.array(Z)%P;p=(a-1)*(t-1)+1-h;assert len(X)==p
 V,N=actual_normals(X,Z,P,range(t));S=evals(N,e[-1],t,P);K=Kmat(s,f,P)
 for i,H in enumerate(S):
  Q=K[i,:,None]*(U-U[i])%P;assert H.shape==(t,h) and rank(np.column_stack([H,Q]),P)==rank(H,P)==rank(Q,P)==h
 M=np.vstack([np.hstack([int(row[i])*S[i]%P for i in range(t)]) for row in Y]);assert rank(M,P)==rank(M.T,P)==h*t
 literal=0
 if a*p*t<=500:
  _,Nall=actual_normals(X,Z,P);D=sum(Ni.shape[1] for Ni in Nall);DY=np.zeros((h,p),np.int64);DY[:,:t]=Y
  J=jac(X,np.eye(p,dtype=np.int64),Z,[e[-1]]*h,DY,P);assert rank(J,P)==a*p*t-D+h*t;literal=1
 return literal


def residue_obstruction():
 ncount=0
 for j in range(1,10001):
  n=10*j+1;a,b,c=3*n-1,3*n+1,4*n+2;r=(18*n*n+9*n-2)//5
  assert r%2 and all(w%2==0 for w in (a,b,c));assert a<=b<=c< (a-1)*(b-1)
  assert r*(a+b+c-2)-a*b*c==2
  for w,x,y in [(a,b,c),(b,a,c),(c,a,b)]:
   s=x+y-2;d=x*y-r;assert 0<w<s and d>0 and gcd(s,d)==1
   # No two-part split can avoid extra marks: each part residue is 1,
   # and equality forces an even r. Confirm the modular minimum directly.
   v=(-pow(d,-1,s))%s
   assert not (2*v==w and 2*((d*v+1)//s)==r)
  ncount+=1
 # Independently enumerate all nontrivial two-way splits in the smaller family members.
 count=0
 for j in range(1,21):
  n=10*j+1;a,b,c=3*n-1,3*n+1,4*n+2;r=(18*n*n+9*n-2)//5
  for w,x,y in [(a,b,c),(b,a,c),(c,a,b)]:
   s=x+y-2;d=x*y-r
   for t in range(1,w):
    assert (d*t+s-1)//s+(d*(w-t)+s-1)//s==r+1;count+=1
 print('obstruction parameter identities',ncount,'independent split enumeration',count,flush=True)


def check_shared(a,b,c,P):
 r=(a*b*c+a+b+c-3)//(a+b+c-2);s=a+b-2;d=a*b-r
 # balanced two-way partition; both local capacity bounds use a shared label
 t1=c//2;t2=c-t1;p1=(d*t1+s-1)//s;p2=(d*t2+s-1)//s;assert p1+p2==r+1
 assert 0<p1<=r and 0<p2<=r
 for attempt in range(8):
  rng=np.random.default_rng(2026+attempt);X=rng.integers(1,P,(r,a));Y=rng.integers(1,P,(r,b));Z=np.zeros((r,c),np.int64)
  # labels 0..p1-2 only block1, labels p1-1..r-2 only block2, last shared.
  Z[:p1-1,:t1]=rng.integers(1,P,(p1-1,t1));Z[p1-1:r-1,t1:]=rng.integers(1,P,(p2-1,t2));Z[-1]=rng.integers(1,P,c)
  # quotient all rank-one pair third arms via exact nullspace
  E=np.array([np.outer(x,y).ravel() for x,y in zip(X,Y)],np.int64)%P;V=null(E,P)
  if V.shape[1]!=d:continue
  Aeye=np.eye(a,dtype=np.int64);Beye=np.eye(b,dtype=np.int64)
  F=[np.vstack([[np.outer(u,y).ravel() for u in Aeye],[np.outer(x,v).ravel() for v in Beye]])@V%P for x,y in zip(X,Y)]
  base=[];images=[];expected=[];local=[]
  for t,ids,z in [(t1,range(p1-1),Z[:,:t1]),(t2,range(p1-1,r-1),Z[:,t1:])]:
   C=np.vstack([np.einsum('kd,l->kdl',F[i],z[i]).reshape(a+b,d*t) for i in ids])%P
   B=null(C,P);base.append(B.shape[1]);expected.append(d*t-len(ids)*s)
   M=np.einsum('kd,l->kdl',F[-1],z[-1]).reshape(a+b,d*t)@B%P
   images.append(M);local.append(rank(M,P))
  joint=rank(np.column_stack(images),P)
  if joint!=sum(base):continue
  assert base==expected and all(x==y for x,y in zip(local,base))
  dense=None
  if a*b*c<=3000:
   J=jac(X,Y,Z,[],[],P);dense=rank(J,P);assert dense==a*b*c
  print('shared',P,(a,b,c),'r',r,'widths',(t1,t2),'marks',(p1,p2),'residuals',base,'joint',joint,'dense',dense,'attempt',attempt,flush=True);return
 print('shared unresolved',P,(a,b,c),'r',r,'last residuals',base,'last joint',joint,flush=True)

if __name__=='__main__':
 for P in (1009,1013):
  build,counts=make_builder(P);ct=lit=0
  for t in range(2,15):
   for h in range(1,t):
    if t%2 and min(h,t-1-h) in {1,(t-1)//2} and h!=t-1:continue
    if (t+h)%3 and (t,h) not in [(9,3),(11,3),(13,5)]:continue
    for a in (3,4):lit+=normal_reconstruction(a,build(t,h),P);ct+=1
  print('actual selected normal reconstructions',P,ct,'literal partial Jacobians',lit,flush=True)
 residue_obstruction()
 for P in (1009,1013):
  for x in [(6,7,9),(10,14,16),(8,16,20)]:check_shared(*x,P)
 print('ALL_DECLARED_ACTUAL_CHECKS_COMPLETED',flush=True)
