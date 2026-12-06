import numpy as np
from audit import rank,check

def jac(X,Y,Z,p):
 a,b,c=X.shape[1],Y.shape[1],Z.shape[1]
 return np.concatenate([np.einsum('ia,ib,ic->iabc',u,v,w).reshape(-1,a*b*c) for x,y,z in zip(X,Y,Z) for u,v,w in [(np.eye(a,dtype=np.int64),np.tile(y,(a,1)),np.tile(z,(a,1))),(np.tile(x,(b,1)),np.eye(b,dtype=np.int64),np.tile(z,(b,1))),(np.tile(x,(c,1)),np.tile(y,(c,1)),np.eye(c,dtype=np.int64))]])%p

def run(n,u,v,q,t,p,seed):
 # same exact factors and RNG order as audit.check
 rng=np.random.default_rng(seed);U,V=u-q,v-q;D=U*V
 B=rng.integers(0,p,(q,n,U));C=rng.integers(0,p,(q,n,V));Y=rng.integers(0,p,(t,U));Z=rng.integers(0,p,(t,V));X=rng.integers(0,p,(n,t))
 d,base,R,single,R0,local=check(n,u,v,q,t,p,np.random.default_rng(seed));limit=n*u*v-base+R
 I=np.eye(n,dtype=np.int64);P=np.roll(I,1,axis=0);Q=np.eye(q,dtype=np.int64)
 best=0
 for eta in (1,2,3):
  XX=[];YY=[];ZZ=[]
  for j in range(q):
   T=(I+eta*j*P)%p
   if rank(T,p)<n:break
   for i in range(n):XX.append(T[:,i]);YY.append(np.r_[Q[j],B[j,i]]);ZZ.append(np.r_[Q[j],C[j,i]])
  if len(XX)!=n*q:continue
  for k in range(t):XX.append(X[:,k]);YY.append(np.r_[np.zeros(q,dtype=np.int64),Y[k]]);ZZ.append(np.r_[np.zeros(q,dtype=np.int64),Z[k]])
  g=rank(jac(np.array(XX),np.array(YY),np.array(ZZ),p),p);best=max(best,g)
  if g>=limit:break
 print('literal',n,u,v,q,t,p,'seed',seed,'limit',limit,'actual',best,'N',n*u*v,flush=True)
 assert best>=limit

def main():
 cases=[(3,3,3),(3,5,5),(5,5,5),(5,8,8),(5,10,11),(5,8,9),(6,8,10),(7,9,11),(8,11,13),(5,9,23),(6,10,25),(7,12,23)]
 for p in (1009,1013):
  for i,(a,b,c) in enumerate(cases):
   s=a+b+c-2;r=(a*b*c+s-1)//s;q,t=divmod(r,c);run(c,a,b,q,t,p,6120700+i)
 # test min(q,U)*min(q,V) extension on actual axis sizes q>U
 for n,u,v,q,t in [(5,6,12,4,2),(5,7,12,4,1),(3,5,9,3,1),(4,5,10,3,2)]:
  run(n,u,v,q,t,1009,6120800+n+u)
if __name__=='__main__':main()
