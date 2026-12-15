# Executed locally over F_1009 with seed 161205. See PROOF.md.
# Results: specialized band exact-rank 100; actual radial marks 100;
# fractional full ranks 42/42,35/35,42/42; near-full exact 100;
# literal local H3 block 897/897 (9,17,39), B=7. Total 304.
# Arithmetic scan logs (1019 formats): added local options 17,24,31,
# additional global plans 0 in all three variants. Scan source and logs
# are in the local companion ZIP; not included in this repository file.
import numpy as np
from math import gcd
P=1009
rng=np.random.default_rng(161205)
def rand(*s):return rng.integers(0,P,s,dtype=np.int64)
def elim(A):
 A=np.array(A,dtype=np.int64).copy()%P
 h,w=A.shape; piv=[]
 for j in range(w):
  nz=np.flatnonzero(A[len(piv):,j])
  if not len(nz):continue
  i=len(piv); k=i+int(nz[0]); A[[i,k]]=A[[k,i]]
  A[i]=A[i]*pow(int(A[i,j]),-1,P)%P
  col=A[:,j].copy();col[i]=0
  A=(A-col[:,None]*A[i])%P;piv.append(j)
  if len(piv)==h:break
 return A,piv
def rank(A):return len(elim(A)[1])
def null(A):
 R,p=elim(A);f=[i for i in range(A.shape[1]) if i not in p];N=np.zeros((len(f),A.shape[1]),np.int64)
 for k,j in enumerate(f):
  N[k,j]=1
  for i,l in enumerate(p):N[k,l]=-R[i,j]%P
 return N
def actual_W(s,B,e):
 n=s*B-e
 if n==0:return np.eye(s*B,dtype=np.int64).reshape(-1,s,B)
 for _ in range(5):
  x=rand(n,s);y=rand(n,B);W=null((x[:,:,None]*y[:,None,:]).reshape(n,s*B))
  if len(W)==e:return W.reshape(-1,s,B)
 raise AssertionError('radial rank')
def eval_rank(W,cs,M,B):
 C=max(cs,default=0); Z=rand(M,C);cols=[]
 for Wi,ci in zip(W,cs):
  Xi=rand(M,Wi.shape[1]);q=np.einsum('ms,esb->mbe',Xi,Wi)%P
  if ci and len(Wi):cols.append((q[:,:,:,None]*Z[:,None,None,:ci]).reshape(M*B,-1)%P)
 return rank(np.concatenate(cols,axis=1)) if cols and M else 0
def make_bands(ss,ks,ps):
 G=len(ps);B=sum(ps);out=[]
 for s,ki in zip(ss,ks):
  Wi=[];off=0
  for k,p in zip(ki,ps):
   assert k<=s
   for j in range(k):
    w=np.zeros((s,B),np.int64);w[j,off:off+p]=rand(p);Wi.append(w)
   off+=p
  out.append(np.array(Wi,dtype=np.int64).reshape(-1,s,B))
 return out
def test_bands(ss,ks,ps,cs,M,actual=False):
 B=sum(ps);es=[sum(k) for k in ks]
 bound=sum(min(p*M,sum(k[j]*min(ci,M) for k,ci in zip(ks,cs))) for j,p in enumerate(ps))
 W=make_bands(ss,ks,ps)
 assert eval_rank(W,cs,M,B)==bound,(ss,ks,ps,cs,M,bound)
 if actual:
  assert all(e<=min(s*B,B+max(0,s-2)) for s,e in zip(ss,es))
  for _ in range(5):
   rr=eval_rank([actual_W(s,B,e) for s,e in zip(ss,es)],cs,M,B)
   if rr>=bound:break
  else:raise AssertionError(('actual',ss,ks,ps,cs,M,bound,rr))
 return bound
N=0
for _ in range(100):
 G=int(rng.integers(1,5)); ps=list(map(int,rng.integers(1,4,G))); ss=list(map(int,rng.integers(1,5,int(rng.integers(1,5)))));ks=[list(map(int,rng.integers(0,s+1,G))) for s in ss];cs=list(map(int,rng.integers(1,6,len(ss))));M=int(rng.integers(1,10))
 test_bands(ss,ks,ps,cs,M);N+=1
print('specialized band exact-rank cases',N)
N=0
for _ in range(100):
 B=int(rng.integers(2,9)); G=int(rng.integers(1,B+1));ps=[1]*G;ps[-1]+=B-G;ss=list(map(int,rng.integers(1,5,int(rng.integers(1,5)))));ks=[]
 for s in ss:
  e=int(rng.integers(0,min(s*G,B+max(0,s-2))+1));ks.append([e//G+(j<e%G) for j in range(G)])
 cs=list(map(int,rng.integers(1,5,len(ss))));M=int(rng.integers(1,9));test_bands(ss,ks,ps,cs,M,True);N+=1
print('actual radial-mark cases',N)
for ss,ks,ps,cs,M in [([4,4],[[4,3],[3,4]],[3,3],[3,3],7),([4,4],[[4,3],[3,4]],[3,3],[2,3],6),([3,3,3],[[3,2,2],[2,3,2],[2,2,3]],[2,2,2],[2,2,2],7)]:
 print('fractional example',ss,ks,ps,cs,M,'rank',test_bands(ss,ks,ps,cs,M,True),'domain',sum(sum(k)*ci for k,ci in zip(ks,cs)))
N=0
for _ in range(100):
 B=int(rng.integers(1,9)); k=int(rng.integers(1,6));ts=[];remain=B
 for i in range(k):
  t=int(rng.integers(0,remain+1));ts.append(t);remain-=t
 es=[B-t for t in ts];cs=list(map(int,rng.integers(1,6,k)));M=int(rng.integers(1,12));C=sum(cs)
 expected=remain*min(M,C)+sum(t*min(M,C-ci) for t,ci in zip(ts,cs))
 for _ in range(5):
  W=[actual_W(1,B,e) for e in es]
  if eval_rank(W,cs,M,B)==expected:break
 else:raise AssertionError((B,ts,cs,M,expected))
 N+=1
print('near-full exact rank cases',N)
def local():
 ss=[4,4,1];es=[8,8,7];B=7;c=39;T=2
 xs=[];ys=[];Ws=[];owners=[];n=0
 for i,(s,e) in enumerate(zip(ss,es)):
  ni=s*B-e;x=rand(ni,s);y=rand(ni,B)
  W=null((x[:,:,None]*y[:,None,:]).reshape(ni,s*B)) if ni else np.eye(s*B,dtype=np.int64)
  assert len(W)==e
  X=np.zeros((ni,sum(ss)),np.int64);X[:,sum(ss[:i]):sum(ss[:i+1])]=x
  xs.append(X);ys.append(y);Ws.append(W.reshape(e,s,B));owners.extend([i]*ni);n+=ni
 X=np.concatenate(xs);Y=np.concatenate(ys);Z=np.zeros((n,c),np.int64);Z[:,T:]=rand(n,c-T)
 extX=np.zeros((55,sum(ss)),np.int64);extZ=np.zeros((55,c),np.int64)
 extX[:5,:8]=rand(5,8);extZ[:5,:T]=rand(5,T)
 extX[5:7,8:]=rand(2,1);extZ[5:7,:T]=rand(2,T)
 pos=7
 for i,mi in enumerate([8,8,32]):
  extX[pos:pos+mi,sum(ss[:i]):sum(ss[:i+1])]=rand(mi,ss[i]);extZ[pos:pos+mi,T:]=rand(mi,c-T);pos+=mi
 assert pos==55
 XL=np.concatenate([X,extX]);ZL=np.concatenate([Z,extZ])
 left=[];right=[]
 for i,(s,e,W) in enumerate(zip(ss,es,Ws)):
  q=np.einsum('ms,esb->mbe',XL[:,sum(ss[:i]):sum(ss[:i+1])],W)%P
  left.append((q[:,:,:,None]*ZL[:,None,None,:]).reshape(len(XL)*B,e*c)%P)
  q=np.einsum('mb,esb->mse',Y,W)%P
  rr=(q[:,:,:,None]*Z[:,None,None,:]).reshape(n*s,e*c)%P
  z=np.zeros((n*sum(ss),e*c),np.int64)
  z.reshape(n,sum(ss),e*c)[:,sum(ss[:i]):sum(ss[:i+1]),:]=rr.reshape(n,s,e*c)
  right.append(z)
 A=np.concatenate([np.concatenate(left,axis=1),np.concatenate(right,axis=1)],axis=0)
 return rank(A),sum(es)*c
rr,target=local();assert rr==target,(rr,target)
print('literal local H3 annihilator rank',rr,'/',target,'for (9,17,39), B=7')
