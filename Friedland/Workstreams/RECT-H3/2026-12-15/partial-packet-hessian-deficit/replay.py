import numpy as np
from check import test
P=1009

def echelon(A, reduced=False):
 A=np.array(A,dtype=np.int64,copy=True)%P;n,m=A.shape;piv=[];j=0
 for k in range(m):
  hits=np.flatnonzero(A[j:,k])
  if not len(hits):continue
  i=j+int(hits[0]);A[[i,j]]=A[[j,i]];A[j,k:]=A[j,k:]*pow(int(A[j,k]),-1,P)%P
  start=0 if reduced else j+1;idx=np.flatnonzero(A[start:,k])+start;idx=idx[idx!=j]
  if len(idx):A[idx,k:]=(A[idx,k:]-A[idx,k,None]*A[j,k:])%P
  piv.append(k);j+=1
  if j==n:break
 return A,piv

def rank(A):return len(echelon(A)[1])

def check(a,b,c,seed):
 old,new,g,Y,s,tag,r,E,S,k,_=test(a,b,c);L=a+b-2;K=r-g*c;small=c-s;m=g*c+s
 assert tag=='partial'
 rng=np.random.default_rng(seed);x=rng.integers(1,P,(r,a));y=rng.integers(1,P,(r,b))
 rad=np.einsum('ij,ik->ijk',x,y).reshape(r,a*b)%P;RR,piv=echelon(rad,True);assert len(piv)==r
 free=[i for i in range(a*b) if i not in piv]
 def quot(w):
  w=np.asarray(w).reshape(-1,a*b)%P;return (w[:,free]-w[:,piv]@RR[:r,free])%P
 Ix=np.eye(a,dtype=np.int64);Iy=np.eye(b,dtype=np.int64)
 R=[quot([np.outer(Ix[j],y[i]) for j in range(1,a)]+[np.outer(x[i],Iy[j]) for j in range(1,b)]) for i in range(r)]
 assert all(rank(v)==L for v in R)
 groups=[];start=0;dest=[None]*c
 for size in [g]*small+[g+1]*s:groups.append(list(range(start,start+size)));start+=size
 if g>=2:
  for i in range(small):dest[i]=(i+1)%small
 for i in range(s):dest[small+i]=i%small
 cross=[];tang=[]
 for grp in groups:
  t=len(grp);T=np.vstack([R[i] for i in grp]);assert rank(T)==min(E,t*L-t*(t-1));tang.append(T)
  cross.append(quot([np.outer(x[i],y[j]) for i in grp for j in grp if i!=j]) if t>1 else np.empty((0,E),np.int64))
 local=0
 for i,T in enumerate(tang):
  C=[cross[j] for j in range(c) if dest[j]==i];base=rank(T);bound=base+min(E-base,sum(len(v) for v in C));actual=rank(np.vstack([T]+C));assert actual==bound,(i,actual,bound);local+=bound
 Z=np.zeros((r,c),np.int64)
 for j,grp in enumerate(groups):
  for h,i in enumerate(grp):
   Z[i,j]=1
   if dest[j] is not None:Z[i,dest[j]]=h+1
 if m<r:Z[m:]=rng.integers(0,P,(r-m,c))
 M=np.vstack([np.einsum('j,kl->kjl',Z[i],R[i]).reshape(L,c*E) for i in range(m)])
 rk=rank(M);assert rk>=local,(a,b,c,rk,local)
 eta=m*L-local;assert eta+(r-m)*(L-k)-S==new
 full=rank(np.vstack([np.einsum('j,kl->kjl',Z[i],R[i]).reshape(L,c*E) for i in range(r)])) if m<r else rk
 print((a,b,c),'g,Y,s',g,Y,s,'eta',eta,'selected rank',rk,'>=',local,'full specialized',full,'/',c*E,'Hessian bound',new,flush=True)

if __name__=='__main__':
 for i,(a,b,c) in enumerate([(4,4,5),(4,5,6),(6,11,12),(7,7,8),(7,8,10),(7,9,12),(7,13,16),(7,14,17),(7,16,20),(9,13,14)]):check(a,b,c,20261215+i)

# Observed local run:
# (4, 4, 5) g,Y,s 1 2 2 eta 4 selected rank 38 >= 38 full specialized 40 / 40 Hessian bound 0
# (4, 5, 6) g,Y,s 1 3 4 eta 10 selected rank 60 >= 60 full specialized 60 / 60 Hessian bound 0
# (6, 11, 12) g,Y,s 2 6 6 eta 18 selected rank 432 >= 432 full specialized 432 / 432 Hessian bound 0
# (7, 7, 8) g,Y,s 2 5 4 eta 8 selected rank 232 >= 232 full specialized 232 / 232 Hessian bound 0
# (7, 8, 10) g,Y,s 2 5 5 eta 15 selected rank 310 >= 310 full specialized 310 / 310 Hessian bound 0
# (7, 9, 12) g,Y,s 2 5 6 eta 24 selected rank 396 >= 396 full specialized 396 / 396 Hessian bound 0
# (7, 13, 16) g,Y,s 2 12 11 eta 6 selected rank 768 >= 768 full specialized 768 / 768 Hessian bound 0
# (7, 14, 17) g,Y,s 2 13 12 eta 10 selected rank 867 >= 864 full specialized 867 / 867 Hessian bound 0
# (7, 16, 20) g,Y,s 2 15 15 eta 15 selected rank 1140 >= 1140 full specialized 1140 / 1140 Hessian bound 0
# (9, 13, 14) g,Y,s 3 8 7 eta 28 selected rank 952 >= 952 full specialized 952 / 952 Hessian bound 0
