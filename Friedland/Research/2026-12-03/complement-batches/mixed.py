from verify import *

def one(a,t,k,u,P,seed):
 h=t-k;p=(a-1)*(t-1)+1-h;b=p+u;d=a*t-p;M=t//k;rem=p%M;D=p*h+d*u;qE,rE=divmod(d*u,t)
 assert t%k==0 and 1<=rE<=rem<M
 rng=np.random.default_rng(seed);X=rng.integers(P,size=(p,a));Z=rng.integers(P,size=(p,t));V,N=normals(X,Z,P);Bs=N+[V]*u
 assert V.shape==(a*t,d) and all(H.shape==(a*t,h) for H in N)
 EX=rng.integers(P,size=(qE,a));EY=rng.integers(P,size=(qE,u));A=stack([ev([V]*u,x,y,t,P) for x,y in zip(EX,EY)],d*u)
 assert rank(A,P)==qE*t;Ker=null(A,P);star=rng.integers(P,size=a);ey=rng.integers(P,size=u);W=ev([V]*u,star,ey,t,P)@Ker%P
 assert rank(W,P)==rE
 S=[np.einsum('a,ath->th',star,H.reshape(a,t,h))%P for H in N];assert all(rank(A,P)==h for A in S)
 T=[null(A.T,P).T for A in S];ids=[]
 for j in range(p):
  if len(ids)==rE:break
  if rank(Z[ids+[j]]@W%P,P)>len(ids):ids.append(j)
 assert len(ids)==rE
 ids += [i for i in range(p) if i not in ids][:rem-rE];rest=[i for i in range(p) if i not in ids]
 groups=[rest[i:i+M] for i in range(0,len(rest),M)]+[ids]
 assert all(rank(np.vstack([T[i] for i in G]),P)==min(t,k*len(G)) for G in groups)
 DX=list(EX);DY=[np.r_[np.zeros(p,np.int64),y] for y in EY]
 for G in groups:
  for i in G[1:]:
   y=np.zeros(b,np.int64);y[G[0]]=1;y[i]=-1;DX.append(star);DY.append(y)
 y=np.zeros(b,np.int64);y[ids[0]]=1;y[p:]=ey;DX.append(star);DY.append(y)
 assert len(DX)==(D+t-1)//t
 A=stack([ev(Bs,x,y,t,P) for x,y in zip(DX,DY)],D)
 for q in range(len(DX)+1):assert rank(A[:q*t],P)==min(D,q*t)
 lit=0
 if a*b*t<=800:
  J=jac(X,np.eye(b,dtype=np.int64)[:p],Z,DX,DY,P);assert rank(J,P)==a*b*t;lit=1
 return len(DX)+1,lit

def main():
 for P in (1009,1013):
  cases=prefix=lit=retry=0
  for a,t,k in [(3,6,2),(4,6,3),(3,8,2),(4,8,2),(3,9,3),(4,9,3),(4,10,2),(3,12,3),(3,12,4)]:
   h=t-k;p=(a-1)*(t-1)+1-h;M=t//k;d=a*t-p
   for u in range(1,t+1):
    if not 1<=d*u%t<=p%M:continue
    for j in range(12):
     try:out=one(a,t,k,u,P,831+j);break
     except AssertionError:
      if j==11:raise
    cases+=1;prefix+=out[0];lit+=out[1];retry+=j
  print('mixed carry',P,'setups',cases,'prefix checks',prefix,'literal full Jacobians',lit,'retries',retry)
 print('ALL_MIXED_CHECKS_PASSED')
if __name__=='__main__':main()
