from math import gcd,lcm
from fractions import Fraction
from collections import Counter

def local(u,v,d,L,K):
 c=min(u-3,v-d-1); f=d+c+1; A=u-3-c
 a,b=divmod(v,f)
 terms=[(a,f-b),(a+1,b)]
 R=sum(count*min(L,K*(m+1)) for m,count in terms)
 C=sum(count*min(m,max(0,L-K*(m+1))) for m,count in terms)
 return min(L*d,R-max(0,L-C)+K*A)

def neighbor(u,S,d):
 D=S+d
 if D%d==0:return (1,D//d),(1,D//d)
 if D>u*d:return (1,D//d+1),(1,D//d)
 lo=(0,1);hi=(1,1)
 for l in range(1,u+1):
  k=d*l//D
  if k*D==d*l:
   g=gcd(k,l);return (k//g,l//g),(k//g,l//g)
  if k*lo[1]>lo[0]*l:lo=(k,l)
  if (k+1)*hi[1]<hi[0]*l:hi=(k+1,l)
 return lo,hi

def old(u,v,d,r,t):
 S=u+v-2;D=S+d;(p,q),(P,Q)=neighbor(u,S,d)
 return max(0,P*r-Q*t)*(q*d-p*D)

if __name__=='__main__':
 C=Counter(); examples=[];byu=Counter()
 for u in range(5,41):
  for v in range(u,301):
   S=u+v-2
   for d in range(2,v-1):
    D=S+d;r=u*v-D
    if r*d%D:continue
    t=r*d//D;n=r-t
    if not v<=n<=(u-1)*(v-1):continue
    g=gcd(d,D);L,K=D//g,d//g
    if not u<L<=v or K==1:continue
    B=old(u,v,d,r,t);G=lcm(gcd(r,u),gcd(r,v),gcd(r,n))
    C['eligible']+=1
    if local(u,v,d,L,K)==L*d:
     C['max']+=1
     if B>=G:
      C['not_old']+=1;byu[u]+=1
      if len(examples)<100:examples.append((u,v,n,r,d,L,K,B,G))
 print(C);print(byu);print(examples)
