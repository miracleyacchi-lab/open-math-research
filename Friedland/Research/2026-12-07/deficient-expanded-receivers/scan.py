from math import gcd,lcm
from functools import lru_cache
from collections import Counter
import sys

def cd(a,b):return -(-a//b)

def params(a,b,d):
 S=a+b-2;D=S+d;r=a*b-D;L,e=divmod(D,d);u=min(a-3,b-d-1)
 if not (4<=a<=b and 2<=d<=b-2 and r>=b and 0<L*u<e<d and L+1<=b):return None
 h=d-e;B=tuple(min(u*i+j*min(L,(D-(d+u)*i)//d) for i in range(L+1) if (d+u)*i<D) for j in range(1,h+1))
 return S,D,r,L,e,u,h,B

def cap(F,W,h,e,V,B,uc=None,ur=None,upper=None):
 lo=max(0,F*h-W*e);hi=F*h
 if not F or not W or not h:return lo
 if uc is not None:hi=min(hi,uc+h)
 if ur is not None:hi=min(hi,ur)
 if upper is not None:hi=min(hi,upper)
 assert hi>=lo
 base=lo;v=min(W,V)
 def ok(x):
  if x<=base:return True
  p=cd(x,F);T=cd(W*e-F*h+x,W)
  if uc is not None:p=max(p,x-uc)
  if ur is not None:T=max(T,e+x-ur)
  return p<=h and T<=e and all(j*(h-p)>=v*max(0,T+B[j-1]-e) for j in range(1,p+1))
 while lo<hi:
  x=(lo+hi+1)//2
  if ok(x):lo=x
  else:hi=x-1
 return lo

def allocation(F,W,H,E):
 q,s=divmod(H,E)
 return E*min(W,F*q)+s*min(F,max(0,W-F*q))

def local_cap(F,W,h,e,L,u,b,full_coordinate=False):
 if (L+1)*F+L*W>b:return None
 R=min(F*h,W*L*u)
 if full_coordinate:
  assert L==2
  R=max(R,min(F*h,allocation(F,W,h+3*u,e)))
 return F*h-R

@lru_cache(maxsize=40000)
def grid(F,W,h,e,L,u,b,B,full_coordinate,mode):
 V=(b-L-1)//L;A=L+1;U={}
 for i in range(F+1):
  for j in range(W+1):
   if not i or not j:U[i,j]=i*h;continue
   lim=U[i-1,j]+U[i,j-1]-max(0,(i-1)*h-(j-1)*e)
   for x in range(1,min(i,6)+1):
    for y in range(1,min(j,6)+1):
     if x==i and y==j:continue
     lim=min(lim,U[x,y]+U[i-x,j-y])
   if mode:
    loc=local_cap(i,j,h,e,L,u,b,full_coordinate and mode>=2)
    if loc is not None:lim=min(lim,loc)
   U[i,j]=cap(i,j,h,e,V,B,U[i-1,j],U[i,j-1],lim)
 return U[F,W]

def main(amax=16,bmax=45,count=30):
 cnt=Counter();new=[];improved=[];tile_examples=[]
 for a in range(4,amax+1):
  for b in range(a,bmax+1):
   for d in range(2,b-1):
    z=params(a,b,d)
    if z is None:continue
    S,D,r,L,e,u,h,B=z;fc=(d+u==b-1)
    if fc:assert L==2
    lo=max(b,(r-1)*S//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
    for c in range(lo,hi+1):
     k=r-c;F=r-k*L;W=k-F
     if not (1<=F<=count and 1<=W<=count):continue
     assert W*e>=F*h and cd(a*b*c,S+c)==r
     G=lcm(gcd(r,a),gcd(r,b),gcd(r,c));cnt['eligible']+=1;cnt['full_coordinate']+=fc
     old=grid(F,W,h,e,L,u,b,B,fc,0)
     p=grid(F,W,h,e,L,u,b,B,fc,1)
     n=grid(F,W,h,e,L,u,b,B,fc,2) if fc else p
     assert n<=p<=old
     cnt['old_zero']+=old<G;cnt['partial_zero']+=p<G;cnt['new_zero']+=n<G
     cnt['partial_strict']+=p<old;cnt['coordinate_strict']+=n<p
     if n<old and len(improved)<15:improved.append((a,b,c,r,d,L,e,u,h,F,W,G,old,p,n))
     if old>=G>n:
      cnt['extra']+=1;cnt['extra_perfect']+=r*S==c*D;cnt['extra_direct']+=n==0;cnt['extra_coordinate']+=p>=G
      if len(new)<30:new.append((a,b,c,r,d,L,e,u,h,F,W,G,old,p,n))
    if fc:
     for F in range(1,min(6,b//3)+1):
      for W in range(1,(b-3*F)//2+1):
       low=max(0,F*h-W*e);old=cap(F,W,h,e,(b-3)//2,B)
       nc=local_cap(F,W,h,e,L,u,b,True)
       assert nc>=low
       if nc<old and len(tile_examples)<15:tile_examples.append((a,b,d,L,e,u,h,F,W,old,nc))
 print('FINAL',dict(cnt));print('EXTRA',new);print('IMPROVED',improved);print('LOCAL_TILE_EXAMPLES',tile_examples)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
