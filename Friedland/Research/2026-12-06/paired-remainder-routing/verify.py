import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'grouped-remainder-routing'))
import numpy as np
from audit import rank,null
from check import data

def paired(n,u,v,r,prime,rng):
 old,cap,(q,t,U,V,d,A,w,P,S)=data(n,u,v,r)
 pred=list(range(n));X=np.zeros((n,t),np.int64)
 for k in range(P):
  pred[2*k]=2*k+1;pred[2*k+1]=2*k;X[2*k:2*k+2,k]=1
 for h in range(2*P,n):pred[h]=h-1 if h>2*P else n-1
 for k in range(S):X[2*P+k,P+k]=1
 B=rng.integers(0,prime,(q,n,U));C=rng.integers(0,prime,(q,n,V));Y=rng.integers(0,prime,(t,U));Z=rng.integers(0,prime,(t,V))
 blocks=[];dims=[]
 for h in range(n):
  i=pred[h];cols=[np.outer(B[j,k]-B[j,h],C[j,k]-C[j,h]).ravel() for j in range(q) for k in range(n) if k!=h]
  cols += [np.outer(B[k,i]-B[k,h],C[j,i]-C[j,h]).ravel() for j in range(q) for k in range(q) if j!=k]
  cols += [np.outer(y,z).ravel() for y,z in zip(Y,Z)]
  K=null(np.array(cols,dtype=np.int64),prime).reshape(-1,U,V);dims.append(len(K));bb=[]
  for k in range(t):
   aa=K@Z[k]%prime;cc=Y[k]@K%prime
   bb.append(np.column_stack((aa,cc,aa@B[:,h].T,cc@C[:,h].T))*X[h,k]%prime)
  blocks.append(np.hstack(bb) if bb else np.zeros((len(K),0),np.int64))
 M=np.vstack(blocks);actual=sum(dims)-rank(M,prime)
 return cap,actual,dims,P

def pair_limit(n,u,v,r,prime,rng):
 _,_,(q,t,U,V,d,A,w,P,S)=data(n,u,v,r)
 if not d or not t:return None
 b=rng.integers(0,prime,(q,U));c=rng.integers(0,prime,(q,V));y=rng.integers(0,prime,U);z=rng.integers(0,prime,V)
 cols=[np.outer(bb,cc).ravel() for bb in b for cc in c]+[np.outer(y,z).ravel()]
 for _ in range(q*(n-2)+t-1):cols.append(np.outer(rng.integers(0,prime,U),rng.integers(0,prime,V)).ravel())
 K=null(np.array(cols,dtype=np.int64),prime).reshape(-1,U,V);aa=K@z%prime;cc=y@K%prime
 ordinary=np.column_stack((aa,cc));diff=np.column_stack((aa@b.T,cc@c.T))%prime
 E=np.block([[ordinary,diff],[ordinary,np.zeros_like(diff)]])
 return len(K),rank(ordinary,prime),rank(diff,prime),rank(E,prime),(d,min(d,A),min(d,w),min(d,A)+min(d,w))

def main():
 rng=np.random.default_rng(2026120611);cases=[]
 for a in range(3,10):
  for b in range(a,13):
   for c in range(b,min(26,(a-1)*(b-1))+1):
    r=(a*b*c+a+b+c-3)//(a+b+c-2)
    for n,u,v in [(a,b,c),(b,a,c),(c,a,b)]:
     old,cap,ds=data(n,u,v,r)
     if ds[7] and ds[4]:cases.append((n,u,v,r))
 chosen=[cases[i] for i in np.linspace(0,len(cases)-1,70,dtype=int)]
 for case in [(6,8,9,21),(6,10,11,27),(6,12,13,33),(5,5,12,15),(3,3,3,4),(5,3,5,7),(7,3,7,10)]:
  if case not in chosen:chosen.append(case)
 for p in (1009,1013):
  good=full=limitgood=limitcount=fail=0
  for case in chosen:
   cap,actual,dims,P=paired(*case,p,rng);good+=actual<=cap;full+=actual==0;fail+=actual>cap
   x=pair_limit(*case,p,rng)
   if x is not None:
    limitcount+=1;limitgood+=x[:4]==x[4]
   print(p,case,'pairs',P,'cap',cap,'actual',actual,'limit',x,flush=True)
  print('SUMMARY',p,len(chosen),'cap_pass',good,'full',full,'limit_pass',limitgood,'limit_count',limitcount,'cap_fail',fail,flush=True)
if __name__=='__main__':main()
