from math import gcd,lcm
from collections import Counter
from functools import lru_cache
from prior import params,cap,cd

# Non-full-coordinate case. D=b+t+1, hence u=a-3.
def indicator_parameters(a,b,d):
 z=params(a,b,d)
 if z is None:return None
 S,D,r,L,e,u,h,B=z;t=d+u;g=e-L*u
 if t>=b-1:return None
 assert u==a-3 and D==b+t+1 and L>=2 and b==(L-1)*t+g-1
 H0=t-g;assert H0==h+(L+1)*u>0
 s0=min(L+1,g+1);m0=cd(L+1,s0)
 n0=None if m0==1 else max(0,(L-2*m0)//(m0-1))
 return z,g,H0,s0,m0,n0

def single_rank(n,L,u,g,H0,n0):
 bonus=min(g,L)*(n if n0 is None else min(n,n0))
 return min(H0,n*L*u+bonus)

def local_rank(F,W,h,L,u,g,H0,n0):
 if not F or not W:return 0
 q,s=divmod(W,F)
 return min(F*h,(F-s)*single_rank(q,L,u,g,H0,n0)+s*single_rank(q+1,L,u,g,H0,n0))

@lru_cache(maxsize=50000)
def grid(F,W,h,e,L,u,b,B,g,H0,n0,mode):
 V=(b-L-1)//L;U={}
 for i in range(F+1):
  for j in range(W+1):
   if not i or not j:U[i,j]=i*h;continue
   lim=U[i-1,j]+U[i,j-1]-max(0,(i-1)*h-(j-1)*e)
   for x in range(1,min(i,6)+1):
    for y in range(1,min(j,6)+1):
     if x==i and y==j:continue
     lim=min(lim,U[x,y]+U[i-x,j-y])
   if (L+1)*i+L*j<=b:
    rr=min(i*h,j*L*u) if not mode else max(min(i*h,j*L*u),local_rank(i,j,h,L,u,g,H0,n0))
    lim=min(lim,i*h-rr)
   U[i,j]=cap(i,j,h,e,V,B,U[i-1,j],U[i,j-1],lim)
 return U[F,W]

def main(amax=12,bmax=30,count=24):
 cnt=Counter();examples=[];improved=[];perfect=[];more=[];certs=[]
 for a in range(4,amax+1):
  for b in range(a,bmax+1):
   for d in range(2,b-1):
    p=indicator_parameters(a,b,d)
    if p is None:continue
    z,g,H0,s0,m0,n0=p;S,D,r,L,e,u,h,B=z
    lo=max(b,(r-1)*S//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
    for c in range(lo,hi+1):
     k=r-c;F=r-k*L;W=k-F
     if not (1<=F<=count and 1<=W<=count):continue
     assert W*e>=F*h and cd(a*b*c,S+c)==r
     G=lcm(gcd(r,a),gcd(r,b),gcd(r,c));cnt['eligible']+=1
     cnt['g_ge_L']+=g>=L;cnt['clustered_eligible']+=g<L and n0>0
     old=grid(F,W,h,e,L,u,b,B,g,H0,n0,0)
     cnt['old_zero']+=old<G
     if old<G:
      cnt['new_zero']+=1;continue
     new=grid(F,W,h,e,L,u,b,B,g,H0,n0,1)
     assert new<=old
     cnt['new_zero']+=new<G;cnt['strict']+=new<old
     row=(a,b,c,r,d,L,e,u,g,H0,F,W,G,old,new,n0)
     if new<old and len(improved)<15:improved.append(row)
     if new<G:
      cnt['extra']+=1;cnt['extra_direct']+=new==0;cnt['extra_perfect']+=r*S==c*D
      cnt['extra_clustered']+=g<L
      if len(examples)<20:examples.append(row)
      if r*S==c*D and len(perfect)<12:perfect.append(row)
      if g<L and len(more)<12:more.append(row)
      if r*d<=1000:certs.append(row)
 print('FINAL',dict(cnt));print('EXTRA',examples);print('PERFECT',perfect);print('CLUSTERED',more);print('SMALL_CERTS',sorted(certs,key=lambda x:x[3]*x[4])[:20]);print('IMPROVED',improved)
if __name__=='__main__':
 import sys
 main(*map(int,sys.argv[1:]))
