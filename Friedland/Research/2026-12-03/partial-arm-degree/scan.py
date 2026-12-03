"""Reproduce the single-axis partial degree and incidence filters."""
from math import gcd,lcm
from functools import lru_cache
from collections import Counter
def divceil(x,y):return -(-x//y)
def grouped(a,b,c,r):
 m,k=divmod(r,c)
 def q(j):return max(0,max(a-j,0)*max(b-j,0)-r+j)
 return (c-k)*q(m)+k*q(m+1)
def U(ds,r):
 a,b,c=ds
 return min(grouped(a,b,c,r),grouped(b,c,a,r),grouped(a,c,b,r))
def L(ds,r):return lcm(*(gcd(n,r) for n in ds))
@lru_cache(None)
def minrank(a,b,m):
 return next((j for j in range(1,min(a,b)+1) if j*(a+b-j)>m),None)
def arms(ds,r):
 a,b,c=ds;m=r-1;pairs=[(a,b),(a,c),(b,c)]
 normal=[minrank(x-1,y-1,m-1) for x,y in pairs]
 scalar=[minrank(x,y,m) for x,y in pairs]
 if None in normal or None in scalar:return None
 ab,ac,bc=normal;sab,sac,sbc=scalar
 return (min(max(ab,ac),sbc),min(max(ab,bc),sac),min(max(ac,bc),sab))
def degrees(ds,r,x):
 out=[]
 for n in ds:
  g=gcd(n,r)
  if x%g:return None
  m=n//g
  out.append((-(x//g)*pow(r//g,-1,m))%m or m)
 return out
def marked_bound(n,u,v,r,m):
 k,j=divmod(m,n)
 def q(i):return max(0,max(0,u-i)*max(0,v-i)-r+i)
 return (n-j)*q(k)+j*q(k+1)
def budget_lines(ds,r):
 ans=[]
 for i,n in enumerate(ds):
  u,v=[ds[j] for j in range(3) if j!=i]
  ans.append([(r-m,marked_bound(n,u,v,r,m)) for m in sorted(set(range(0,r,n))|{r-1})])
 return ans
def candidates(ds,r,V,H,mode):
 a,b,c=ds;N=a*b*c;d=sum(ds)-2;mod=L(ds,r)
 q=arms(ds,r) if mode>=2 else (1,1,1)
 if q is None:return 0
 lines=budget_lines(ds,r) if mode==3 else None
 for x in range(H//mod*mod,0,-mod):
  p=min(d,V-x)
  if p<=0:continue
  z=degrees(ds,r,x)
  if z is None:continue
  cap=[min(d-n,p-h,(N-x)//r-n if mode else d-n) for n,h in zip(ds,q)]
  if not all(u<=v for u,v in zip(z,cap)) or sum(z)>2*p:continue
  if lines is not None and not all(all(k*t+x<=W for k,W in row) for t,row in zip(z,lines)):continue
  return x
 return 0
if __name__=='__main__':
 C=Counter()
 for a in range(3,21):
  for b in range(a,41):
   for c in range(b,min(100,(a-1)*(b-1))+1):
    if a==3 and b==c and b%2:continue
    ds=(a,b,c);N=a*b*c;d=sum(ds)-2;r=divceil(N,d)
    if r-1<c:continue
    H=U(ds,r);V=U(ds,r-1);V=V//L(ds,r-1)*L(ds,r-1)
    old,avg,new,mixed=(candidates(ds,r,V,H,i) for i in range(4))
    B=N-(r-1)*d
    oo,nn=(candidates(ds,r,B,min(H,B-1),i) for i in (0,2))
    C['formats']+=1;C['all_arm_improved']+=avg<old;C['incidence_improved']+=new<avg
    C['total_improved']+=new<old;C['coprime_improved']+=new<old and L(ds,r)==1
    C['mixed_improved']+=mixed<new;C['mixed_zero']+=new>0 and mixed==0
    C['mixed_coprime_improved']+=mixed<new and L(ds,r)==1
    C['conditional_zero']+=oo>0 and nn==0
    C['conditional_coprime_zero']+=oo>0 and nn==0 and L(ds,r)==1
 print(dict(C))
# Consolidated equivalent of original two scan scripts, not separately executed in this commit.
