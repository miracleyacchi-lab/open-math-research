from math import gcd,isqrt
from functools import lru_cache

def divisors(n):
    for k in range(1,isqrt(n)+1):
        if n%k==0:
            yield k
            if k*k!=n:yield n//k

@lru_cache(None)
def reachable(u,v,m,ds,dl):
    U=m*(m-1);V=m*(m+1)
    states={(0,0)}
    for d in [ds]*u+[dl]*v:
        poss=[(i,j) for i in range(min(u,d//U)+1) for j in range(min(v,(d-i*U)//V)+1)]
        states={(i+x,j+y) for i,j in states for x,y in poss if i+x<=u and j+y<=v}
    return states

best=[];allgood=[];cnt=0
for a in range(6,61):
 for b in range(a,301):
  s=a+b-2; ab=a*b
  for D in divisors(ab*s):
   if not a+b-1<=D<ab:continue
   r=ab-D;c=r*s//D
   if not b<=c<=(a-1)*(b-1):continue
   m,t=divmod(r,c)
   if m<2 or t==0 or a<2*(m+1)+2:continue
   dm=(a-m)*(b-m)-(r-m);dn=(a-m-1)*(b-m-1)-(r-m-1)
   if min(dm,dn)<=0:continue
   G=gcd(t,c-t);u=(c-t)//G;v=t//G
   N=2*(u*m+v*(m+1));
   if G<2 or N>b or u+v>30:continue
   cnt+=1
   U=m*(m-1);V=m*(m+1)
   poss=reachable(u,v,m,dm,dn)
   one=any((u-i)+(v-j)<=1 for i,j in poss)
   cand=[((u-i)*U+(v-j)*V,u-i,v-j) for i,j in poss if (u-i)+(v-j)>=2 and (u-i)*U+(v-j)*V<=b-m-2]
   if cand:
    k,p,q=min(cand)
    tup=(a,b,c,r,m,u,v,dm,dn,k,p,q,N,G,one)
    allgood.append(tup)
    if not one:best.append(tup)
print('FILTERED',cnt,'FULL_BY_SUFFICIENT_CLUSTER_TEST',len(allgood),'NO_SINGLE_MIXED_WITHIN_FIXED_CLUSTER',len(best));print('EXAMPLES',best[:15])
# Explicit unbounded perfect family; arithmetic only, not the proof of rank.
for q in range(10001):
    a=4*q+13;w=16*q*q+87*q+114;b=9*w-a+2;g=9*q+20;c=w*g;r=(4*w-1)*g
    p=(9*w-4)//12;e=9*w-3-12*p;K=3*(w-1)+e;N=8*w-2
    s=a+b-2
    assert a<=b<=c<=(a-1)*(b-1) and r*(s+c)==a*b*c
    assert 0<=p<=w-1 and 1<=e<=12 and (a-3)*(b-3)-(r-3)==9*w-3 and (a-4)*(b-4)-(r-4)==3
    assert N<=min(b,r) and K<=b-5 and 8<=a-2
    assert K==6+12*(w-1-p) and 3*(w-1)>12
print('ALL_FAMILY_ARITHMETIC_PASSED',10001)
