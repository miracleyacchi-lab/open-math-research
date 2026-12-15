# Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3
# Executed local version: specialized passed 80; actual passed 80;
# single-core t=1..8 nullity zero; literal blocks 425/425,350/350,
# 576/576,352/352,352/352; whole quotients 775/775 and 1280/1280;
# row-plane packing 143/143. Scan code and plans are in the run's local ZIP.
import numpy as np
P=1009
rng=np.random.default_rng(164316)
def rand(*s): return rng.integers(0,P,s,dtype=np.int64)
def elim(A):
 A=np.array(A,dtype=np.int64).copy()%P; h,w=A.shape;p=[]
 for j in range(w):
  nz=np.flatnonzero(A[len(p):,j])
  if not len(nz):continue
  i=len(p); k=i+int(nz[0]); A[[i,k]]=A[[k,i]]; A[i]=A[i]*pow(int(A[i,j]),-1,P)%P
  col=A[:,j].copy();col[i]=0;A=(A-col[:,None]*A[i])%P;p.append(j)
  if len(p)==h:break
 return A,p
def rank(A):return len(elim(A)[1])
def null(A):
 R,p=elim(A);f=[i for i in range(A.shape[1]) if i not in p];N=np.zeros((len(f),A.shape[1]),np.int64)
 for k,j in enumerate(f):
  N[k,j]=1
  for i,l in enumerate(p):N[k,l]=-R[i,j]%P
 return N
def check(ss,ks,ps,qs,C,M,actual):
 B=sum(ps); es=[sum(k) for k in ks]; ns=[s*B-e for s,e in zip(ss,es)]; assert min(ns)>=0
 W=[]; Z=[]
 for s,e,ki,ni in zip(ss,es,ks,ns):
  if actual:
   x,y=rand(ni,s),rand(ni,B); mat=(x[:,:,None]*y[:,None,:]).reshape(ni,s*B); Wi=null(mat).reshape(-1,s,B)
   assert len(Wi)==e
   for x0,y0 in zip(x,y):
    a=np.einsum('s,esb->be',x0,Wi); b=np.einsum('b,esb->se',y0,Wi)
    assert rank(np.vstack([a,b]))==e
  else:
   wi=[];off=0
   for k,p in zip(ki,ps):
    for u in range(k):
     w=np.zeros((s,B),np.int64);w[u,off:off+p]=rand(p);wi.append(w)
    off+=p
   Wi=np.array(wi,dtype=np.int64).reshape(e,s,B)
  W.append(Wi);Z.append(null(rand(ni,C)))
 dims=[len(w)*len(z) for w,z in zip(W,Z)]; N=sum(dims)
 dy=[];off=0
 for p,q in zip(ps,qs):
  for _ in range(q):
   y=np.zeros(B,np.int64); y[off:off+p]=rand(p);dy.append(y)
  off+=p
 dy=np.array(dy,dtype=np.int64).reshape(-1,B); dz=rand(len(dy),C); ez=rand(M,C)
 eq=[];off=0;ext=[]
 for s,wi,zi,d in zip(ss,W,Z,dims):
  u=np.einsum('qb,esb->qse',dy,wi)%P; v=dz@zi.T%P
  block=(u[:,:,:,None]*v[:,None,None,:]).reshape(len(dy)*s,d)%P
  padded=np.zeros((len(block),N),np.int64);padded[:,off:off+d]=block;eq.append(padded);off+=d
  ex=rand(M,s); u=np.einsum('ms,esb->mbe',ex,wi)%P; v=ez@zi.T%P
  ext.append((u[:,:,:,None]*v[:,None,None,:]).reshape(M*B,d)%P)
 eq.append(np.concatenate(ext,axis=1)); rr=rank(np.vstack(eq)); nullity=N-rr
 bound=0
 for j,p in enumerate(ps):
  rem=[max(0,C-ni-qs[j]) for ni in ns]
  bound+=sum(ki[j]*ci for ki,ci in zip(ks,rem))-min(p*M,sum(ki[j]*min(ci,M) for ki,ci in zip(ks,rem)))
 assert nullity<=bound,(ss,ks,ps,qs,C,M,actual,nullity,bound)
 return nullity,bound
for actual in [False,True]:
 count=0
 for _ in range(80):
  G=int(rng.integers(1,4));ps=list(map(int,rng.integers(1,4,G)));B=sum(ps)
  ss=list(map(int,rng.integers(1,5,int(rng.integers(1,4)))));ks=[]
  for s in ss:
   e=int(rng.integers(1,min(s*G,B+max(0,s-2))+1));ks.append([e//G+int(j<e%G) for j in range(G)])
  qs=list(map(int,rng.integers(0,4,G)));C=int(rng.integers(1,12));M=int(rng.integers(0,9))
  check(ss,ks,ps,qs,C,M,actual);count+=1
 print('actual' if actual else 'specialized','passed',count)
for t in range(1,9):
 result=check([3],[[2,2]],[1,2],[t,0],5+2*t,2*t,True)
 assert result==(0,0)
 print('single-core family t',t,'nullity',result[0])
def block_check(a,b,c,blocks):
 r=(a*b*c+a+b+c-3)//(a+b+c-2); ns=[a*B-e for B,e in blocks];assert sum(ns)==r
 x=rand(r,a); z=rand(r,c); start=0; totals=0
 for (B,e),n in zip(blocks,ns):
  ii=slice(start,start+n); y=rand(n,B)
  W=null((x[ii,:,None]*y[:,None,:]).reshape(n,a*B)).reshape(-1,a,B);assert len(W)==e
  left=np.einsum('ra,eab->rbe',x,W)%P
  left=(left[:,:,:,None]*z[:,None,None,:]).reshape(r*B,e*c)%P
  right=np.einsum('nb,eab->nae',y,W)%P
  right=(right[:,:,:,None]*z[ii,None,None,:]).reshape(n*a,e*c)%P
  actual=rank(np.vstack([left,right]));assert actual==e*c,(a,b,c,B,e,actual)
  print('literal block',a,b,c,'width',B,'rank',actual,'/',e*c);totals+=actual;start+=n
 print('literal whole quotient',a,b,c,totals,'/',(a*b-r)*c)
block_check(9,9,25,[(5,17),(4,14)])
block_check(10,11,32,[(5,18),(3,11),(3,11)])
def row_plane_check():
 s,B,Q,M=10,3,13,48
 W=np.zeros((11,s,B),dtype=np.int64);W[0,0,0]=1;W[1,0,1]=1
 for k in range(1,s): W[k+1,k]=rand(B)
 x=rand(M,s);z=rand(M,Q)
 q=np.einsum('ms,esb->mbe',x,W)%P
 assert rank((q[:,:,:,None]*z[:,None,None,:]).reshape(M*B,-1))==11*Q
 print('row-plane packing rank',11*Q,'/',11*Q)
row_plane_check()
