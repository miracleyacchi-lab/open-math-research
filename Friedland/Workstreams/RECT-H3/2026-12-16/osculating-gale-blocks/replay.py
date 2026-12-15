"""Reproduce the osculating Gale block criteria and finite-field diagnostics.
Python 3 + numpy. The optional scan baseline is prior check.py from the
partial-packet run (70ca1ae4584ce2f85b81c1b78cf43b9d3accbb69);
save it as baseline_partial_packet.py and run with --scan.
The local split scripts were executed; this combined copy was not rerun.
No finite computation is used in the proof.
"""
from collections import Counter
from math import comb
from random import Random
import numpy as np
import sys

def cd(x,y):return (x+y-1)//y
def parameters(a,b,c):
 L=a+b-2;r=cd(a*b*c,L+c);E=a*b-r;H=r-c;S=r*L-c*E
 return L,r,E,H,S
def gale_blocks(a,b,c):
 L,r,E,H,S=parameters(a,b,c);D=E-b
 if H<=0 or D<0:return None
 costs=[0]+[max(1,cd(j*(c+j),H+(a-1)*j)) for j in range(1,a-1)]
 dp=[0]+[b+1]*D;prev=[0]*(D+1)
 for n in range(1,D+1):
  for j in range(1,min(a-2,n)+1):
   val=dp[n-j]+costs[j]
   if val<dp[n]:dp[n]=val;prev[n]=j
 if dp[D]>b:return None
 out=[];n=D
 while n:
  j=prev[n];assert j
  out.append((costs[j],j));n-=j
 if dp[D]<b:out.append((b-dp[D],0))
 assert sum(x for x,j in out)==b and sum(j for x,j in out)==D
 assert sum((a-1)*x-j for x,j in out)==r
 assert all((r-((a-1)*x-j))*j<=H*(x+j) for x,j in out)
 return out
def independence(a,b,d,t):
 A=a-2;E=a+b-2+d
 if t*d>E:return False
 if t==2:return 2*d<=E-2
 if t>=4 and d>=A:return True
 if t==3 and d>=2*A:return True
 B0=1+cd(t-1,a-1)
 return (t-1)*d<=b-B0
def star(a,b,c):
 L,r,E,H,S=parameters(a,b,c);d=E-L
 if not 0<d<L-2:return False
 if H>=c:return True
 if H<=0:return False
 q=cd(c-H,H);t=q+2
 return t<=r and independence(a,b,d,t)

def scan():
 from baseline_partial_packet import test
 counts=Counter();by=Counter()
 for a in range(4,19):
  for b in range(a,33):
   for c in range(b+1,(a-1)*(b-1)):
    counts['all']+=1
    L,r,E,H,S=parameters(a,b,c)
    if c>=L:counts['long']+=1
    blocks=gale_blocks(a,b,c);st=star(a,b,c)
    if not(blocks or st):continue
    t=test(a,b,c);old=t is None or t[1]<=0
    if blocks:
     counts['gale']+=1;counts['gale_long']+=c>=L;counts['gale_perfect']+=S==0
     if not old:counts['gale_add_vs_partial']+=1;by[(E//L,'gale')]+=1
    if st:
     counts['star']+=1;counts['star_long']+=c>=L;counts['star_perfect']+=S==0
     if not old and not blocks:counts['star_only_add_vs_partial']+=1;by[(E//L,'star')]+=1
    if not old:counts['union_add_vs_partial']+=1
 print(counts);print('by:',by)

P=1009
rng=Random(20261216)
def rref(A):
 A=np.array(A,dtype=np.int64,copy=True)%P
 if A.ndim!=2:raise ValueError(A.shape)
 m,n=A.shape;i=0;piv=[]
 for j in range(n):
  nz=np.flatnonzero(A[i:,j])
  if not len(nz):continue
  k=i+int(nz[0]);A[[i,k]]=A[[k,i]]
  A[i]=A[i]*pow(int(A[i,j]),-1,P)%P
  coeff=A[:,j].copy();coeff[i]=0
  A=(A-coeff[:,None]*A[i])%P
  piv.append(j);i+=1
  if i==m:break
 return A,piv
def rank(A):return len(rref(A)[1])
def null(A):
 R,piv=rref(A);n=R.shape[1];free=[j for j in range(n) if j not in piv]
 N=np.zeros((n,len(free)),dtype=np.int64)
 for k,j in enumerate(free):
  N[j,k]=1
  for l,i in enumerate(piv):N[i,k]=-R[l,j]%P
 return N
def randvec(n):return np.array([rng.randrange(P) for _ in range(n)],dtype=np.int64)
def jets(e,h,alpha):
 return np.array([[comb(j,k)*pow(alpha,j-k,P)%P if j>=k else 0 for k in range(h)] for j in range(e)],dtype=np.int64)
def osculating_test():
 C=Counter()
 for e in range(1,12):
  for h in range(1,e+1):
   for H in range(1,6):
    for n in sorted({1,max(1,e*H//h-1),max(1,e*H//h),(e*H+h-1)//h,(e*H+h-1)//h+1}):
     target=min(n*h,e*H)
     for attempt in range(4):
      alpha=rng.sample(range(1,P),n)
      cols=[np.kron(randvec(H)[:,None],jets(e,h,x))%P for x in alpha]
      rr=rank(np.concatenate(cols,axis=1));C['attempts']+=1
      if rr==target:break
     assert rr==target,(e,h,H,n,rr,target)
     C['cases']+=1
     if e%h and n>(e//h)*H:C['euclidean_residual_cases']+=1
 print('osculating',C)
def block_test(a,b,c):
 L,r,E,H,S=parameters(a,b,c);blocks=gale_blocks(a,b,c)
 assert blocks is not None
 xs=[randvec(a) for _ in range(r)];gamma=np.array([randvec(r) for _ in range(H)])
 assert rank(gamma)==H
 owner=[];ys=[]
 for j,(B,h) in enumerate(blocks):
  n=(a-1)*B-h;owner.extend([j]*n);ys.extend(randvec(B) for _ in range(n))
 assert len(owner)==r
 summary=[]
 for j,(B,h) in enumerate(blocks):
  e=B+h;ids=[i for i in range(r) if owner[i]==j]
  W=null(np.array([np.kron(xs[i],ys[i]) for i in ids]))
  assert W.shape==(a*B,e),(j,W.shape)
  for i in ids:
   X=np.kron(xs[i].reshape(1,a),np.eye(B,dtype=np.int64))
   Y=np.kron(np.eye(a,dtype=np.int64),ys[i].reshape(1,B))
   assert rank(np.vstack((X,Y))@W%P)==e
  cols=[]
  for i in range(r):
   if owner[i]==j:continue
   X=np.kron(xs[i].reshape(1,a),np.eye(B,dtype=np.int64));K=null(X@W%P)
   assert K.shape==(e,h)
   if h:cols.append(np.kron(gamma[:,i,None],K)%P)
  target=(r-len(ids))*h
  actual=rank(np.concatenate(cols,axis=1)) if cols else 0
  assert actual==target,(a,b,c,j,target,actual)
  summary.append((B,h,target,e*H))
 print('block PASS',a,b,c,'blocks',summary,'total domain',sum(t for _,_,t,_ in summary))
def tangent_test(a,b,c):
 L,r,E,H,S=parameters(a,b,c);cols=[]
 for _ in range(r):
  x,y,z=randvec(a),randvec(b),randvec(c)
  cols.append(np.kron(np.eye(a,dtype=np.int64),np.kron(y,z)[:,None]))
  cols.append(np.kron(x[:,None],np.kron(np.eye(b,dtype=np.int64),z[:,None])))
  cols.append(np.kron(np.kron(x,y)[:,None],np.eye(c,dtype=np.int64)))
 M=np.concatenate(cols,axis=1)%P
 rr=rank(M);assert rr==a*b*c,(a,b,c,rr)
 print('literal PASS',a,b,c,rr)
if __name__=='__main__':
 if '--scan' in sys.argv:scan()
 else:
  osculating_test()
  for a,b,c in [(4,4,6),(4,6,10),(4,7,13),(5,20,35),(6,6,7)]:
   if gale_blocks(a,b,c):block_test(a,b,c)
  for a,b,c in [(4,5,8),(4,7,12),(5,7,12),(5,8,13)]:
   if star(a,b,c):tangent_test(a,b,c)

# Observed local logs (split-script version):
# Counter({'all': 56305, 'long': 53945, 'union_add_vs_partial': 4886,
# 'gale': 4806, 'gale_long': 4774, 'star': 2954, 'star_long': 2953,
# 'gale_add_vs_partial': 2935, 'star_only_add_vs_partial': 1951,
# 'gale_perfect': 272, 'star_perfect': 117})
# osculating Counter({'attempts': 1362, 'cases': 1361, 'euclidean_residual_cases': 486})
# block PASS 4 4 6 blocks [(2, 2, 8, 8), (2, 2, 8, 8)] total domain 16
# block PASS 4 6 10 blocks [(3, 2, 14, 20), (3, 2, 14, 20)] total domain 28
# block PASS 4 7 13 blocks [(3, 2, 20, 20), (3, 2, 20, 20), (1, 0, 0, 4)] total domain 40
# block PASS 5 20 35 blocks [(2, 1, 54, 78), (3, 3, 156, 156), (3, 3, 156, 156), (3, 3, 156, 156), (3, 3, 156, 156), (3, 3, 156, 156), (3, 3, 156, 156)] total domain 990
# literal PASS 4 5 8 160
# literal PASS 4 7 12 336
