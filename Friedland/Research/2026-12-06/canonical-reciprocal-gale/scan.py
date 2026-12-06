from math import gcd,lcm
from collections import Counter

def neighbors(u,S,d):
 D=S+d
 if D%d==0:return (1,D//d),(1,D//d)
 if D>u*d:
  s=D//d;return (1,s+1),(1,s)
 lo=(0,1);hi=(1,1)
 for l in range(1,u+1):
  k=d*l//D
  if k*D==d*l:
   g=gcd(k,l);return (k//g,l//g),(k//g,l//g)
  if k*lo[1]>lo[0]*l:lo=(k,l)
  if (k+1)*hi[1]<hi[0]*l:hi=(k+1,l)
 assert hi[0]*lo[1]-lo[0]*hi[1]==1
 return lo,hi

def exclude(u,v,r,s,c,h):
 w=s*h;guv=lcm(gcd(r,u),gcd(r,v))
 div=w%guv!=0
 p0=next(p for p in range(1,u+1) if p*(u+v-p)>r)
 inc=all(r*max(p,2*p-w+h)>w*(u*v-w)-max(0,(u-p)*(v-p)-w+1) for p in range(p0,u))
 return div,inc

def run():
 C=Counter();examples=[];perfect=[]
 for u in range(4,25):
  for v in range(u,111):
   S=u+v-2
   for d in range(2,S-1):
    r=u*v-S-d;D=S+d;lo,hi=neighbors(u,S,d)
    p,q=lo;P,Q=hi;s,c=divmod(D,d);h=d-c
    valid=(c>0 and p==P==1 and q==s+1 and Q==s and r>=2*s+3)
    div,inc=exclude(u,v,r,s,c,h) if valid else (False,False)
    low=max(1,(r*d+D-1)//D);high=min((r+S+r*d-1)//(D+1),(r-1)//2,r-v)
    for t in range(low,high+1):
     n=r-t
     if n>(u-1)*(v-1):continue
     assert (n*u*v+n+S-1)//(n+S)==r
     G=lcm(gcd(r,u),gcd(r,v),gcd(r,n));B=0 if t*Q>=P*r else (P*r-Q*t)*(q*d-p*D)
     gain=0
     if valid and (div or inc) and B>0:
      x=r-s*t;y=(s+1)*t-r
      assert x>0 and y>0 and x*h<=y*c and B==x*h
      gain=min(x,y)
      C['div_enabled']+=div; C['inc_enabled']+=inc;C['both_enabled']+=div and inc
     B1=B-gain
     C['formats']+=1;C['old_full']+=B<G;C['new_full']+=B1<G
     C['strict']+=gain>0;C['rounded_strict']+=B1//G<B//G
     if B1<G<=B:
      C['new_only']+=1
      C['new_only_div']+=div;C['new_only_inc']+=inc
      if len(examples)<12:examples.append((u,v,n,r,d,s,h,c,B,B1,G,div,inc))
      if r*(n+S)==n*u*v:
       C['new_perfect']+=1
       if len(perfect)<12:perfect.append((u,v,n,r,d,s,h,c,B,B1,G,div,inc))
 print('same range as prior Farey scan',dict(C));print('examples',examples);print('perfect examples',perfect)
 for b in range(2,2002,2):
  a=b*b+1;u=a*b;v=a*(a-b);D=a*a;S=D-2;L=(b-1)*a;r=D*L;n=S*L;t=2*L;s=(D-1)//2
  assert u*v-r==D and 4<=u<=v<=n<=(u-1)*(v-1) and r*(n+S)==u*v*n
  assert r>=2*s+3 and r-s*t==(s+1)*t-r==L and lcm(gcd(r,u),gcd(r,v))==a and s%a!=0
  assert lcm(gcd(r,u),gcd(r,v),gcd(r,n))==L
 print('unbounded perfect family: 1000 exact arithmetic checks PASS')
if __name__=='__main__':run()
