"""Run python verify.py (NumPy). Exact finite-field checks; proof is THEOREM.md."""
import numpy as np
from modular import rank,kernel,etas,projections

def tree(P,d):
 k=len(P);m=k-d+1;assert set(P)==set(range(m))
 for w in range(k):
  par=list(range(d+m))
  def rt(i):
   while i!=par[i]:i=par[i]
   return i
  for u in range(k):
   a,b=rt(u%d),rt(d+P[(w-u)%k]);assert a!=b,(P,d,w,u);par[a]=b
  assert len({rt(i) for i in range(d+m)})==1
 return k

def ext(P,d,n):return P+list(range(max(P)+1,max(P)+1+n*d))
BASES={(7,3):[0,1,0,1,2,3,4],(8,3):[0,1,2,3,0,4,2,5],(7,5):[0,0,1,2,0,1,2],(11,5):[0,1,0,1,0,1,2,3,4,5,6]}

def params(k,h,b,P):
 L,d=divmod(h-1,k-1);d+=1;m=k-d+1;assert h%k==0 and len(P)==k and b>=L+1+m;tree(P,d)
 S=set(range(L+1));T=[set() for _ in range(k)]
 for j in range(L+1+m,b):T[(j-L-1-m)%k].add(j)
 Cg=[S|{L+1+P[g%k]}|T[g%k] for g in range(h)]
 A=[(u,0) for u in range(h)]+[(u,1) for u in range(k)];B=[(0,j) for j in range(b)];C=[(g,v) for g in range(h) for v in sorted(Cg[g])];a,c=len(A),len(C)
 assert c==h//k*(a+b-2) and a*b*c==h*b*(a+b+c-2)
 return L,d,A,B,C,Cg

def flow(k,h,b,P,p):
 L,d,A,B,C,Cg=params(k,h,b,P);_,Q=projections(h,k,p);count=0
 for w in range(h):
  for t in sorted({0,1,b-1}):
   E=[(u,(t-v)%b) for u in range(k) for v in Cg[(w-u)%h]];n=len(E)
   M=np.zeros((k+b,n),np.int64);M0=np.zeros((k*(L+1)+b,n),np.int64);W=np.zeros((h,n),np.int64)
   for l,(u,j) in enumerate(E):
    M[u,l]=M[k+j,l]=1;M0[k*(L+1)+j,l]=1
    for s in range(L+1):M0[u*(L+1)+s,l]=pow(j,s,p)
    W[u,l]=pow(j,L+1,p)
   assert rank(M,p)==n-(h-1);K=kernel(M0,p);assert K.shape[1]==d-1;R=W@K%p;assert rank(R,p)==d-1
   for g in range(k-d+1):assert not np.any(R[[u for u in range(k) if P[(w-u)%k]==g],:].sum(axis=0)%p)
   assert rank(Q@(R-np.roll(R,-1,axis=0))%p,p)==d-1;count+=1
 return count

def actual(A,B,C,h,b,w,t):
 a,c=len(A),len(C);E=np.array([(i,a+(t-u-v)%b,a+b+j) for i,(x,u) in enumerate(A) for j,(z,v) in enumerate(C) if (x+z)%h==w],np.int64)
 M=np.zeros((a+b+c,len(E)),np.int64);M[E.ravel(),np.repeat(np.arange(len(E)),3)]=1
 return M,E

def lam(A,B,C,h,w):
 a,b,c=map(len,(A,B,C));P=np.zeros((h,a+b+c),np.int64)
 for i,(u,v) in enumerate(A):P[u,i]=1
 for i,(g,v) in enumerate(C):P[(w-g)%h,a+b+i]=-1
 return P

def global_check(k,h,b,P,p,t):
 L,d,A,B,C,_=params(k,h,b,P);Ets=etas(b,L+1,p);a,c=len(A),len(C);_,Q=projections(h,k,p)
 mats=[];kernels=[];lams=[];edges=[]
 for w in range(h):
  M,E=actual(A,B,C,h,b,w,t);K=kernel(M,p);Qw=lam(A,B,C,h,w);assert M.shape[1]==a+b+c-2 and K.shape[1]==h-1 and not np.any(Qw@M%p)
  mats.append(M);kernels.append(K);edges.append(E);lams.append(Qw)
 G1=np.zeros((h*(h-1),h*(h-1)),np.int64);G2=np.zeros_like(G1)
 for w in range(h):
  M,K,E=mats[w],kernels[w],edges[w];D=[]
  for i,eta in enumerate(Ets):
   s=(i+1)*(k-1) if i<L else -1;u=(w+s)%h;F=np.zeros_like(M);values=eta[E[:,1]-a];cols=np.arange(len(E));F[E[:,0],cols]=values;F[E[:,2],cols]=values
   B0=lams[u]@F@K%p;D.append(B0);G=G1 if i<L else G2;G[u*(h-1):(u+1)*(h-1),w*(h-1):(w+1)*(h-1)]+=B0[:-1]
  K1=kernel(np.concatenate(D[:-1],axis=0),p);assert K1.shape[1]==d-1;assert rank(Q@D[-1]@K1%p,p)==d-1
 assert rank(G1,p)==h*(h-d)
 for de in range(1,8):
  r=rank(G1+de*G2,p)
  if r==h*(h-1):break
 assert r==h*(h-1),(k,h,b,p,t,r)
 print('GLOBAL',k,h,b,p,t,r,'/',h*(h-1),'delta',de,flush=True)
 return h

def main():
 ct=cases=0
 for d in range(2,31):
  for m in range(2,d):
   if (d-1)%m:continue
   k=d+m-1;P=[i%m for i in range(k)]
   for n in range(9):ct+=tree(ext(P,d,n),d);cases+=1
 for (k,d),P in BASES.items():
  for n in range(9):ct+=tree(ext(P,d,n),d);cases+=1
 for d in range(2,16):
  for n in range(2,9):
   k=d*n;P=[0]*d+list(range(1,k-d+1));ct+=tree(P,d);cases+=1
 print('TREE_TOTAL',cases,'partition cases',ct,'rotations',flush=True)
 configs=[(4,2,[0,0,1,2]),(6,4,[i%3 for i in range(6)]),(8,5,[i%4 for i in range(8)]),(10,6,[i%5 for i in range(10)]),(7,3,BASES[7,3]),(8,3,BASES[8,3]),(7,5,BASES[7,5]),(11,5,BASES[11,5]),(10,3,ext(BASES[7,3],3,1)),(10,4,ext([i%3 for i in range(6)],4,1))]
 ct=fc=0
 for k,d,P in configs:
  h=k*d;L=(h-d)//(k-1);m=k-d+1
  for b in sorted({L+1+m,h+k}):
   for p in (1009,1013):
    n=flow(k,h,b,P,p);ct+=n;fc+=1;print('FLOW',k,h,b,p,n,flush=True)
 print('FLOW_TOTAL',fc,'format/prime pairs',ct,'weights',flush=True)
 bc=gc=0
 for k,d,P in [configs[i] for i in [0,1,4,5,6]]:
  h=k*d;L=(h-d)//(k-1);b=L+1+k-d+1
  for p in (1009,1013):bc+=global_check(k,h,b,P,p,0);gc+=1
 print('GLOBAL_TOTAL',gc,'coupled matrices',bc,'actual source blocks',flush=True)
 print('ALL_ACCEPTED',flush=True)
if __name__=='__main__':main()
