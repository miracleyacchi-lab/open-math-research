import numpy as np
from check import split,profile
P=1009

def echelon(A,reduced=False):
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

def partition(t,Y,d):
 def rec(n,j):
  if j==1:return min(Y,n*(n-1)),[n]
  vals=[(min(Y,n*(n-1)),[n])]
  for h in range(1,n):
   v,l=rec(n-h,j-1);vals.append((min(Y,h*(2*n-h-1))+v,[h]+l))
  return max(vals,key=lambda p:p[0])
 v,l=rec(t,d);assert v==profile(t,Y)[d];return l

def check(a,b,c,seed):
 new,(s,d,h,eta),g,Y=split(a,b,c);L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r;K=r-g*c;S=K*L-c*Y
 n=c-s;m=g*c+s
 rng=np.random.default_rng(seed);x=rng.integers(1,P,(r,a));y=rng.integers(1,P,(r,b));rad=np.einsum('ij,ik->ijk',x,y).reshape(r,a*b)%P
 RR,piv=echelon(rad,True);assert len(piv)==r
 free=[i for i in range(a*b) if i not in piv]
 def quot(w):
  w=np.asarray(w).reshape(-1,a*b)%P;return (w[:,free]-w[:,piv]@RR[:r,free])%P
 Ix=np.eye(a,dtype=np.int64);Iy=np.eye(b,dtype=np.int64)
 R=[quot([np.outer(Ix[j],y[i]) for j in range(1,a)]+[np.outer(x[i],Iy[j]) for j in range(1,b)]) for i in range(r)]
 assert all(rank(v)==L for v in R)
 groups=[];start=0
 for size in [g]*n+[g+1]*s:groups.append(list(range(start,start+size)));start+=size
 Z=np.zeros((r,c),np.int64);cross=[[] for _ in range(c)]
 for j,grp in enumerate(groups):
  for i in grp:Z[i,j]=1
 for j,grp in enumerate(groups[:n]):
  target=(j+1)%n
  for i,v in enumerate(grp):Z[v,target]=i+1
  cross[target].extend((u,v) for u in grp for v in grp if u!=v)
 receiver=0
 for j,grp in enumerate(groups[n:]):
  sizes=partition(g+1,Y,d+(j<h));off=0
  for size in sizes:
   own=grp[off:off+size];remain=grp[off:];off+=size
   for i,u in enumerate(own):Z[u,receiver]=i+1
   edges=[(u,v) for u in remain for v in remain if u!=v and (u in own or v in own)]
   cross[receiver].extend(edges[:Y]);receiver+=1
 assert receiver<=n
 local=0
 for i,grp in enumerate(groups):
  T=np.vstack([R[j] for j in grp]);base=min(E,len(grp)*L-len(grp)*(len(grp)-1));assert rank(T)==base
  if cross[i]:
   C=quot([np.outer(x[u],y[v]) for u,v in cross[i]]);assert rank(np.vstack([T,C]))==base+len(C),(i,base,len(C))
  local+=base+len(cross[i])
 assert local==m*L-eta
 if m<r:Z[m:]=rng.integers(0,P,(r-m,c))
 M=np.vstack([np.einsum('j,kl->kjl',Z[i],R[i]).reshape(L,c*E) for i in range(r)])
 rk=rank(M[:m*L]);assert rk>=local,(rk,local)
 full=rank(M) if m<r else rk
 assert full==c*E
 print((a,b,c),'g,Y,s',g,Y,s,'d,h',d,h,'eta',eta,'selected',rk,'>=',local,'full',full,'/',c*E,'S',S,'bound',new,flush=True)
if __name__=='__main__':
 for j,shape in enumerate([(9,11,12),(9,13,15),(10,10,12),(11,17,18),(12,14,16)]):check(*shape,20261215+j)

# Observed local log:
# (9,11,12) g,Y,s 3 5 4 d,h 1 4 eta 12 selected 708 >= 708 full 708 / 708 S 12 bound 0
# (9,13,15) g,Y,s 3 6 5 d,h 1 5 eta 10 selected 990 >= 990 full 990 / 990 S 30 bound -3
# (10,10,12) g,Y,s 3 6 4 d,h 1 4 eta 0 selected 720 >= 720 full 720 / 720 S 0 bound 0
# (11,17,18) g,Y,s 4 6 5 d,h 2 3 eta 22 selected 1980 >= 1980 full 1980 / 1980 S 22 bound 0
# (12,14,16) g,Y,s 4 4 4 d,h 2 4 eta 32 selected 1600 >= 1600 full 1600 / 1600 S 32 bound 0
