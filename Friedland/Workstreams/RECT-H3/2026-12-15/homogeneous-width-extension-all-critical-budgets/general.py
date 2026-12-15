"""General a,n primitive perfect-budget blocks and exact homogeneous width extension.
All matrix arithmetic is over GF(1009)."""
import numpy as np
from math import gcd
from field import kernel,fast_rank,P
from homogeneous import mm

def normalized(a,n,v,u,b,M,seed,hom=False):
 T=[v-u]*n+[u]*(n+1)+[0]*(a-2*n-1)
 K=[b-m for m in M]
 if min(K)<1 or min(M)<1 or (not hom and any(m<s for m,s in zip(M,T))):return
 rng=np.random.default_rng(seed)
 Y=[rng.integers(P,size=(b,m),dtype=np.int64) for m in M]
 V=[rng.integers(P,size=(m,a),dtype=np.int64) for m in M]
 C=[rng.integers(P,size=(s,a),dtype=np.int64) for s in T] if hom else [x[:s] for x,s in zip(V,T)]
 Z=[rng.integers(P,size=(s,v),dtype=np.int64) for s in T]
 Pj=[kernel(y.T).T for y in Y];Q=[kernel(z) for z in Z]
 if any(p.shape!=(k,b) for p,k in zip(Pj,K)) or any(q.shape!=(v,v-s) for q,s in zip(Q,T)):return
 py=[[mm(pg,y) for y in Y] for pg in Pj]
 zz=[[mm(z,q) for z in Z] for q in Q]
 O=[];ordinary=0
 if not hom:
  for g in range(a):
   A=np.array([np.outer(py[g][h][:,i],zz[g][h][i]).ravel()%P for h in range(a) if h!=g for i in range(T[h])]).reshape(-1,K[g]*(v-T[g]))
   U=kernel(A);rr=K[g]*(v-T[g])-U.shape[1]
   ordinary+=rr;O.append(U)
 parts=[]
 for h in range(a):
  for i in range(T[h]):
   mask=np.ones(M[h],dtype=bool)
   if not hom:mask[i]=False
   row=[]
   for g in range(a):
    width=K[g]*(v-T[g]) if hom else O[g].shape[1]
    if h==g:row.append(np.zeros((sum(mask),width),dtype=np.int64));continue
    x=np.einsum('jk,l->jkl',py[g][h][:,mask].T,zz[g][h][i]).reshape(sum(mask),-1)%P
    if not hom:x=mm(x,O[g])
    x=x*(V[h][mask,g]-C[h][i,g])[:,None]%P
    row.append(x)
   parts.append(np.concatenate(row,axis=1))
 D=np.concatenate(parts,axis=0)
 if D.shape[0]<D.shape[1] or (hom and D.shape[0]!=D.shape[1]):return
 rr=fast_rank(D)
 if rr!=D.shape[1]:return
 return sum(k*t for k,t in zip(K,T)),ordinary,rr

def params(a,n,v,u,d):
 K=n*v+u;m=(a-n)*v-u;L=v*d;b=L-a+2
 if (m*d-a*(a-2))%K:return
 Q=(m*d-a*(a-2))//K;c=v*Q;R=K*Q;E=K*d
 if not (a<=b<c<(a-1)*(b-1) and c>L and R==(a*b*c+L+c-1)//(L+c)):return
 assert R*L==c*E and E==a*b-R and R//c==n
 return b,c,Q

def lower(a,n,v,u):
 K=n*v+u;m=(a-n)*v-u
 # strict c>L => (m-K)*d > a(a-2); c<(a-1)(b-1) => 
 # v*((a-1)K-m)*d > (a-1)^2*K-v*a(a-2)
 return max((2*a-2+v-1)//v,(a*(a-2))//(m-K)+1,((a-1)**2*K-v*a*(a-2))//(v*((a-1)*K-m))+1,1)

def types(a,n,v,u,Q,full=True):
 T=[v-u]*n+[u]*(n+1)+[0]*(a-2*n-1);cycles,rem=divmod(Q,a)
 M=[cycles*sum(T)+sum(T[(h-l)%a] for l in range(rem)) for h in range(a)]
 assert sum(M)==Q*sum(T)
 out=set()
 for l in range(a if full else min(a,Q)):
  groups=[sorted(M[(l+h)%a] for h in range(start,end)) for start,end in [(0,n),(n,2*n+1),(2*n+1,a)]]
  out.add(tuple(sum(groups,[])))
 return sorted(out)

def progressions(a,n,v,u):
 K=n*v+u;m=(a-n)*v-u;g=gcd(m,K);P=K//g
 sol=[d for d in range(1,P+1) if (m*d-a*(a-2))%K==0];assert len(sol)==1
 low=lower(a,n,v,u);d=sol[0]+max(0,(low-sol[0]+P-1)//P)*P
 assert params(a,n,v,u,d) and (d-P<1 or not params(a,n,v,u,d-P))
 for j in range(a):
  D=d+j*P;_,_,Q=params(a,n,v,u,D)
  yield j,D,Q,a*P

def run(a,n,v,u):
 assert gcd(v,u)==1 and 1<=u<v and a>=2*n+1 and (a-2*n)*v>2*u
 K=n*v+u;m=(a-n)*v-u
 seed=5800000+a*100000+n*10000+v*100+u
 z=normalized(a,n,v,u,a*v,[m]*a,seed,True)
 if not z:print('FAIL homogeneous',a,n,v,u,flush=True);return
 print('HOM',a,n,v,u,seed,z,'PASS',flush=True)
 cnt=0
 for j,D,Q,period in progressions(a,n,v,u):
  if (a,n,v,u,D,Q)==(7,2,7,2,3,4):
   print("PINNED whole Y=6",a,n,v,u,j,D,Q,(7,16,28),flush=True)
   D+=period;_,_,Q=params(a,n,v,u,D)
  if Q<a:
   for i,M in enumerate(types(a,n,v,u,Q,False)):
    s=seed*1000+j*100+10*i
    for t in range(3):
     z=normalized(a,n,v,u,v*D-a+2,M,s+t)
     if z:
      print('BASEACTUAL',a,n,v,u,j,D,Q,M,s+t,z,'PASS',flush=True);cnt+=1;break
    else:print('FAIL actual',a,n,v,u,j,D,M,flush=True);return
   D+=period;_,_,Q=params(a,n,v,u,D)
  for i,M in enumerate(types(a,n,v,u,Q)):
   for d0 in range((D-1)%a+1,D+1,a):
    N=tuple(x-(D-d0)//a*m for x in M)
    if min(N)<1 or any(x<s for x,s in zip(N,[v-u]*n+[u]*(n+1)+[0]*(a-2*n-1))):continue
    if min(v*d0-a+2-x for x in N)<1:continue
    for t in range(2):
     s=seed*100000+j*10000+i*100+t
     z=normalized(a,n,v,u,v*d0-a+2,N,s)
     if z:
      assert sum(z)==v*K*d0
      print('BASE',a,n,v,u,j,D,Q,d0,N,s,z,'PASS',flush=True);cnt+=1;break
    if z:break
   else:print('FAIL base',a,n,v,u,j,D,M,flush=True);return
 print('RATIO',a,n,v,u,'all progressions PASS',cnt,flush=True)
if __name__=='__main__':
 import sys
 for a,n in [(6,2),(7,2),(7,3),(8,3),(9,4)]:
  for v,u in [(3,2),(5,2),(7,2),(7,3)]:
   if (a-2*n)*v>2*u:run(a,n,v,u)
