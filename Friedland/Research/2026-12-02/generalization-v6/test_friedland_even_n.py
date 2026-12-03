from friedland_even_square_second_plateau_20261202 import row_rank_mod, normal_vector
import numpy as np
from collections import defaultdict

def evengroups(n):
 assert n%2==0
 def match(t):return [(i,(i+t)%n) for i in range(n)]
 return [match(2*h)+match(2*h+1) for h in range(n//2)]

def get_factors(n,style='x',which=1):
 g=evengroups(n);c=n*n-n//2;a=n+1;f=[]
 for h,group in enumerate(g):
  for t,(i,j) in enumerate(group):
   x=[0]*a;y=[0]*a;z=[0]*c
   theta=n+1
   x[0]=j+1+theta*(i==j);x[i+1]=1
   y[0]=i+1+theta*(i==j);y[j+1]=1
   if i==0 and j==2*h:
    if style=='x':x[which+1]+=1
    if style=='y':y[which+1]+=1
   if t<len(group)-1:z[h*(2*n-1)+t]=1
   else:
    for k in range(2*n-1):z[h*(2*n-1)+k]=1
   f.append((x,y,z))
 return f,g

def fullrank(n,f,p=101):
 a=n+1;c=len(f[0][-1]);r=len(f)
 M=np.zeros((a*a*c,r*(2*a+c)),dtype=np.int32)
 for t,(x,y,z) in enumerate(f):
  o=t*(2*a+c);X=np.array(x,dtype=np.int32);Y=np.array(y,dtype=np.int32);Z=np.array(z,dtype=np.int32)
  for k in np.flatnonzero(Z):
   for j in np.flatnonzero(Y):M[(np.arange(a)*a+j)*c+k,o+np.arange(a)]=Y[j]*Z[k]
   for i in np.flatnonzero(X):M[(i*a+np.arange(a))*c+k,o+a+np.arange(a)]=X[i]*Z[k]
  for i in np.flatnonzero(X):
   for j in np.flatnonzero(Y):M[(i*a+j)*c+np.arange(c),o+2*a+np.arange(c)]=X[i]*Y[j]
 M%=p;rank=0
 for col in range(M.shape[1]):
  if rank==len(M):break
  ix=np.flatnonzero(M[rank:,col]);
  if len(ix)==0:continue
  row=rank+int(ix[0]);M[[rank,row]]=M[[row,rank]]
  inv=pow(int(M[rank,col]),-1,p)
  if inv!=1:M[rank,col:]=M[rank,col:]*inv%p
  mult=M[rank+1:,col].copy();nz=np.flatnonzero(mult)
  if len(nz):
   ids=nz+rank+1;M[ids,col:]=(M[ids,col:]-mult[nz,None]*M[rank,col:])%p
  rank+=1
 return rank,len(M)

if __name__=='__main__':
 for n in [4,6]:
  import time
  for style,which in [('x',1),('x',n-1),('y',1),('x',0)]:
   t0=time.time();f,g=get_factors(n,style,which)
   k,rows=fullrank(n,f)
   print('EVEN_N',n,style,which,'rank',k,'target',rows,'deficit',rows-k,'t',round(time.time()-t0,2),flush=True)
