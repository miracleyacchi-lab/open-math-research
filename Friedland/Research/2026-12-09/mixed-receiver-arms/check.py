"""Actual shared factors, exact GF1009/1013; no rank-selected seed."""
import ctypes, pathlib, subprocess, numpy as np
root=pathlib.Path(__file__).resolve().parent
subprocess.run(['g++','-O3','-march=native','-shared','-fPIC',str(root/'rank.cpp'),'-o',str(root/'rank.so')],check=True)
lib=ctypes.CDLL(str(root/'rank.so'));lib.gf_rank.argtypes=[np.ctypeslib.ndpointer(dtype=np.int32,flags='C_CONTIGUOUS'),ctypes.c_int,ctypes.c_int,ctypes.c_int];lib.gf_rank.restype=ctypes.c_int

def rank(M,P):
 M=np.array(M%P,dtype=np.int32,order='C');return lib.gf_rank(M,*M.shape,P)

def radial_basis(X,Z,P):
 M=np.einsum('ia,ib->iab',X,Z).reshape(len(X),-1)%P
 h,w=M.shape; piv=[]
 for j in range(w):
  k=len(piv); ids=np.flatnonzero(M[k:,j]);
  if len(ids)==0:continue
  l=k+int(ids[0]); M[[l,k]]=M[[k,l]];M[k]=M[k]*pow(int(M[k,j]),-1,P)%P
  v=M[:,j].copy();v[k]=0;M=(M-v[:,None]*M[k])%P;piv.append(j)
  if len(piv)==h:break
 assert len(piv)==h
 free=np.array([i for i in range(w) if i not in set(piv)]);V=np.zeros((w,len(free)),np.int64);V[free,np.arange(len(free))]=1;V[piv,:]=-M[:,free]%P
 assert not np.any(np.einsum('ia,ib->iab',X,Z).reshape(h,w)@V%P)
 return V.reshape(X.shape[1],Z.shape[1],-1)

def arms(X,Z,V,P):
 A=np.einsum('ib,abv->iav',Z,V)%P; B=np.einsum('ia,abv->ibv',X,V)%P
 # omit one row from each, as x,z are nonzero in every coordinate.
 return A[:,1:,:],B[:,1:,:]

def rows(Y,C,ids,P):
 return np.einsum('ij,ikv->ikjv',Y[ids],C[ids]).reshape(len(ids)*C.shape[1],-1)%P

def params(a,m):
 r=(a*m*m+a+2*m-3)//(a+2*m-2);v=a*m-r;L=a+m-2;sig=r*L-m*v;s,d=divmod(2*v,L);return r,v,L,sig,s,d

def fixture(a,m):
 r,v,L,sig,s,d=params(a,m);rng=np.random.default_rng(2026120902+a*100+m);X=rng.integers(1,90,(r,a));Z=rng.integers(1,90,(r,m));Y=np.zeros((r,m),dtype=np.int64);Y[:s+1,m-2:]=np.column_stack((np.ones(s+1,dtype=np.int64),np.arange(1,s+2,dtype=np.int64)));Y[s:,:m-2]=rng.integers(1,90,(r-s,m-2));return X,Z,Y

def projections():
 n=0
 for a,m in [(9,9),(9,15),(9,21),(11,11),(15,29),(17,19),(17,30),(19,19)]:
  r,v,L,sig,s,d=params(a,m);X,Z,Y=fixture(a,m);Y2=np.column_stack((np.ones(r,dtype=np.int64),np.arange(1,r+1,dtype=np.int64)))
  for P in (1009,1013):
   V=radial_basis(X,Z,P);A,B=arms(X,Z,V,P);C=np.concatenate([A,B],axis=1)
   for t in sorted(set([2,s-1,s,min(a-1,s+1)])):
    I=list(range(t));K=[t];M=rows(Y2,C,I,P);base=rank(M,P);assert base==min(2*v,t*L)
    for D in (A,B,C):
     actual=rank(np.vstack([M,rows(Y2,D,K,P)]),P);want=min(2*v,t*L+D.shape[1]);assert actual==want,(a,m,t,P,D.shape,actual,want);n+=1
  print('projected',a,m,'s',s,'d',d,'sigma',sig,flush=True)
 print('projection checks',n,flush=True)

def mixed():
 for a,m in [(11,11),(9,15),(9,18),(9,21),(17,19)]:
  r,v,L,sig,s,d=params(a,m);X,Z,Y=fixture(a,m);h=max(0,L-d-sig);assert d*h>0
  for P in (1009,1013):
   V=radial_basis(X,Z,P);A,B=arms(X,Z,V,P);C=np.concatenate([A,B],axis=1)
   di=2*v-rank(rows(Y[:,m-2:],C,list(range(s)),P),P)
   dj=(m-2)*v-rank(rows(Y[:,:m-2],C,list(range(s+1,r)),P),P)
   df=m*v-rank(rows(Y,C,list(range(r)),P),P)
   assert di==d and dj>=h and df>=max(0,di+dj-L)
   print('mixed',a,m,P,'d',di,'h_expected',h,'h_actual',dj,'full_corank',df,flush=True)
if __name__=='__main__':
 projections();mixed()

def multi():
 n=0
 for a,b in [(3,3),(4,6),(5,5),(6,4),(7,8),(9,15),(15,9),(17,19)]:
  for t in range(2,min(a,b)+1):
   maxu=min(a,b)-t
   for u,w in {(0,0),(maxu,0),(0,maxu),(maxu//2,maxu-maxu//2)}:
    k=t+u+w;L=a+b-2;cnt=t*L+u*(a-1)+w*(b-1)
    for r in sorted(set([k,max(k,min(a*b,a*b-(cnt+1)//2)),max(k,min(a*b-1,a*b-cnt//2+1))])):
     rng=np.random.default_rng(20261209+a*100000+b*10000+t*1000+u*100+w*10+r);X=rng.integers(1,90,(r,a));Z=rng.integers(1,90,(r,b));Y=np.column_stack((np.ones(r,dtype=np.int64),np.arange(1,r+1,dtype=np.int64)))
     for P in (1009,1013):
      V=radial_basis(X,Z,P);A,B=arms(X,Z,V,P);C=np.concatenate([A,B],axis=1);parts=[rows(Y,C,list(range(t)),P)]
      if u:parts.append(rows(Y,A,list(range(t,t+u)),P))
      if w:parts.append(rows(Y,B,list(range(t+u,k)),P))
      got=rank(np.vstack(parts),P);want=min(2*(a*b-r),cnt);assert got==want,(a,b,t,u,w,r,P,got,want);n+=1
  print('multi',a,b,'cumulative',n,flush=True)
 print('multi checks',n,flush=True)

def constructed(a,b,t,u,w,r):
 """Coordinate construction in proof; pairs remove one-dimensional cells."""
 k=t+u+w;full=set(range(t));R=full|set(range(t+u,k));C=full|set(range(t,t+u));zero={(i,i) for i in range(k)}
 EA=np.eye(a,dtype=np.int64);EB=np.eye(b,dtype=np.int64);X=[EA[i] for i in range(k)];Z=[EB[i] for i in range(k)]
 def add(i,j):
  X.append(sum((EA[x] for x in sorted(set(i))),np.zeros(a,dtype=np.int64)));Z.append(sum((EB[y] for y in sorted(set(j))),np.zeros(b,dtype=np.int64)))
 for i in range(a):
  for j in range(b):
   if i not in R and j not in C and (i,j) not in zero:add([i],[j])
 leftovers=[]
 def pair(cells):
  # each cell is (row,col,color), all colors distinct.
  if len(cells)%2:
   color=len(leftovers)%2
   pos=next(j for j,c in enumerate(cells) if c[2]==color);leftovers.append(cells.pop(pos))
  for l in range(0,len(cells),2):
   i,j,_=cells[l];x,y,_=cells[l+1];add([i,x],[j,y])
 for i in range(a):
  if i not in R:pair([(i,j,j) for j in sorted(C) if (i,j) not in zero])
 for j in range(b):
  if j not in C:pair([(i,j,i) for i in sorted(R) if (i,j) not in zero])
 for l in range(0,len(leftovers)-1,2):
  i,j,_=leftovers[l];x,y,_=leftovers[l+1];add([i,x],[j,y])
 if len(leftovers)%2:
  i,j,_=leftovers[-1];add([i],[j])
 while len(X)<r:add([0],[0])
 return np.array(X[:r]),np.array(Z[:r])

def literal(X,Z,t,u,w):
 r,a=X.shape;b=Z.shape[1];EA=np.eye(a,dtype=np.int64);EB=np.eye(b,dtype=np.int64);E2=np.eye(2,dtype=np.int64);Y=np.column_stack((np.ones(r,dtype=np.int64),np.arange(1,r+1,dtype=np.int64)));out=[]
 for i in range(r):
  out.extend(np.einsum('j,a,b->jab',y,X[i],Z[i]).ravel() for y in E2)
  if i<t+u:out.extend(np.einsum('j,a,b->jab',Y[i],x,Z[i]).ravel() for x in EA)
  if i<t or t+u<=i<t+u+w:out.extend(np.einsum('j,a,b->jab',Y[i],X[i],z).ravel() for z in EB)
 return np.array(out)

def constructed_multi():
 n=0
 for a,b in [(3,3),(4,6),(5,5),(6,4),(7,8),(9,15),(15,9),(17,19)]:
  for t in range(2,min(a,b)+1):
   maxu=min(a,b)-t
   for u,w in {(0,0),(maxu,0),(0,maxu),(maxu//2,maxu-maxu//2)}:
    k=t+u+w;L=a+b-2;cnt=t*L+u*(a-1)+w*(b-1)
    for r in sorted(set([k,max(k,min(a*b,a*b-(cnt+1)//2)),max(k,min(a*b-1,a*b-cnt//2+1))])):
     X,Z=constructed(a,b,t,u,w,r);M=literal(X,Z,t,u,w)
     for P in (1009,1013):
      got=rank(M,P);want=min(2*a*b,2*r+cnt);assert got==want,(a,b,t,u,w,r,P,got,want);n+=1
  print('constructed multi',a,b,'cumulative',n,flush=True)
 print('constructed multi checks',n,flush=True)
