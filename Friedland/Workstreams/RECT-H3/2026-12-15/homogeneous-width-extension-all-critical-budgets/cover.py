"""Arithmetic exact coverage by five progressions per reduced ratio; virtual seed blocks."""
from math import gcd
from base import ranktest
def params(v,u,d):
 K=2*v+u; m=3*v-u; b=v*d-3
 if (m*d-15)%K:return
 Q=(m*d-15)//K;c=v*Q;L=v*d;R=K*Q;E=K*d
 if not (5<=b<c<4*(b-1) and c>L and R==(5*b*c+L+c-1)//(L+c)):return
 assert R*L==c*E and E==5*b-R and R//c==2
 return b,c,Q
def types(v,u,Q,full=True):
 q=v-u;M=[u*Q+(v-2*u)*((2*Q+4-h)//5) for h in range(5)]
 assert sum(M)==(2*v+u)*Q
 out=set()
 for l in range(5 if full else min(5,Q)):
  J={(2*l+j)%5 for j in range(2)}
  out.add(tuple(sorted(M[h] for h in J)+sorted(M[h] for h in range(5) if h not in J)))
 return sorted(out)
def progressions(v,u):
 K=2*v+u;m=3*v-u;g=gcd(K,m);period=K//g
 x=[d for d in range(1,period+1) if (m*d-15)%K==0]
 assert len(x)==1,(v,u,x)
 d=x[0]
 while not params(v,u,d):d+=period
 # strict admissibility holds in all later values: assert via paper arithmetic
 for j in range(5):
  dmin=d+j*period;b,c,Q=params(v,u,dmin)
  yield j,dmin,Q,5*period
def run(v,u):
 m=3*v-u;cnt=0
 for j,d,Q,period in progressions(v,u):
  if Q<5: # first element may be special; later all 5 block types
   for i,M in enumerate(types(v,u,Q,False)):
    seed=58000000+100000*v+10000*u+100*j+10*i
    for t in range(3):
     z=ranktest(v,u,v*d-3,M,seed+t)
     if z:
      print('BASEACTUAL',v,u,j,'d',d,'Q',Q,'M',M,'seed',seed+t,'ranks',z,'PASS',flush=True);cnt+=1;break
    else:
     print('FAIL actual',v,u,j,d,M,flush=True);return
   d+=period;_,_,Q=params(v,u,d)
  for i,M in enumerate(types(v,u,Q)):
   for d0 in range((d-1)%5+1,d+1,5):
    N=tuple(x-(d-d0)//5*m for x in M)
    if any(x<s for x,s in zip(N,[v-u]*2+[u]*3)):continue
    if min(v*d0-3-x for x in N)<1:continue
    for t in range(2):
     seed=580000000+10000000*v+100000*u+1000*j+20*i+t
     z=ranktest(v,u,v*d0-3,N,seed)
     if z:
      assert sum(z)==v*(2*v+u)*d0
      print('BASE',v,u,j,'dmin',d,'Q',Q,'d0',d0,'M',N,'seed',seed,'ranks',z,'PASS',flush=True);cnt+=1;break
    if z:break
   else:
    print('FAIL base',v,u,j,d,M,flush=True);return
 print('RATIO',v,u,'all progressions PASS',cnt,flush=True)
if __name__=='__main__':
 import sys
 lo,hi=map(int,sys.argv[1:3]); 
 for v in range(lo,hi+1):
  for u in range(2,(v-1)//2+1):
   if gcd(v,u)==1:run(v,u)
