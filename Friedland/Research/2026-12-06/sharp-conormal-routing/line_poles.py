"""Exact finite-field audit for all-q=1,d=1 conormal line span theorem."""
import numpy as np
from verify import rref,rank,null

def factors(u,v,p,den):
 # row axis v=m+1, column axis u; y is a polynomial of degree <u.
 m=v-1;delta=pow(den,-1,p);out=[];xs=np.eye(v,dtype=np.int64)
 for i in range(m):
  ti=i+1;tn=(i+1)%m+1
  for j in range(1,u):
   y=np.zeros(u,dtype=np.int64)
   if j==1:y[0]=ti*(tn-delta);y[1]=delta-tn-ti;y[2]=1
   elif j==2:y[0]=-ti;y[1]=1
   else:y[j-1]=-ti;y[j]=1
   out.append(((xs[i]+j*xs[m])%p,y%p))
 return out

def line_rank(u,v,p,den):
 ps=factors(u,v,p,den);E=np.array([np.outer(x,y).ravel()%p for x,y in ps]);r=(u-1)*(v-1)
 assert rank(E,p)==r
 Ks=[]
 for x,y in ps:
  T=np.vstack([E,np.kron(np.eye(v,dtype=np.int64),y.reshape(1,-1)),np.kron(x.reshape(1,-1),np.eye(u,dtype=np.int64))])
  K=null(T,p)
  if len(K)!=1:return -1
  Ks.append(K[0])
 return rank(np.array(Ks),p)

def actual(u,v,n,p):
 S=u+v-2;r=(n*u*v+n+S-1)//(n+S);t=r-n;assert 0<t<n and u*v-r-S==1
 rng=np.random.default_rng(24680+u*100+v*1000+n);x=rng.integers(1,p,size=(r,u));y=rng.integers(1,p,size=(r,v))
 z=np.zeros((r,n),dtype=np.int64);z[:n]=np.eye(n,dtype=np.int64)
 for h in range(n):z[n+h%t,h]=1
 J=[]
 for i in range(r):
  J.extend([np.kron(np.eye(n,dtype=np.int64),np.outer(x[i],y[i]).reshape(1,-1)),np.kron(z[i:i+1],np.kron(np.eye(u,dtype=np.int64),y[i:i+1])),np.kron(z[i:i+1],np.kron(x[i:i+1],np.eye(v,dtype=np.int64)))])
 return r,rank(np.vstack(J),p)

if __name__=='__main__':
 for p in [1009,1013]:
  hist={};count=0
  for u in range(3,10):
   for v in range(max(u,4),13):
    goal=v-1+min(u,v-1)
    for den in range(2,10):
     got=line_rank(u,v,p,den)
     if got==goal:break
    else:raise AssertionError((u,v,p,got,goal))
    count+=1;hist[den]=hist.get(den,0)+1
  print('actual sparse conormal span',p,count,'parameter denominators',hist,flush=True)
  for u,v,n in [(4,4,7),(4,5,9),(5,5,13),(5,5,14),(5,6,17),(5,6,18)]:
   r,k=actual(u,v,n,p);assert k==u*v*n;print('original d1 tangent',p,(u,v,n),r,k,flush=True)
 # Exact arithmetic check of sorted critical q1,d1 cases, not a proof by testing.
 ncases=0;outside=0
 for u in range(3,61):
  for v in range(u,101):
   S=u+v-2;r=(u-1)*(v-1)
   for n in range(max(v,r//2+1),r):
    if (n*u*v+n+S-1)//(n+S)!=r or (u,v,n)==(3,3,3):continue
    t=r-n;l=(n+t-1)//t+1
    assert l<=v-1+min(u,v-1)
    ncases+=1;outside+=l>u
 print('q1 d1 arithmetic cases',ncases,'beyond coordinate anchor condition',outside,flush=True)
