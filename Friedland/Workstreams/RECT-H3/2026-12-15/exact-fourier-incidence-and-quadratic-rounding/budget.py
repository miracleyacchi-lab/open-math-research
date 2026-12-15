"""Exact integer allocation controls only; no actual tangent ranks."""
from fractions import Fraction as F
from math import gcd
def ce(d,n):return -(-d//n)
def shapes(a,b,k,eta):
 L=a+b-2; E=L+k*(b-1)-eta; r=a*b-E
 return L,E,r,max(b+1,a*b*L//(E+1)-L+1),min((a-1)*(b-1)-1,a*b*L//E-L)
def check(a,b,k,eta,c,es):
 L,E,r,lo,hi=shapes(a,b,k,eta);A=(k+1)*L-E
 assert lo<=c<=hi and ce(a*b*c,L+c)==r and sum(es)==(k+1)*c-r
 us=[ce(L*e,A) for e in es]
 assert sum(us)<=c, (a,b,k,eta,c,sum(us))
 for u,e in zip(us,es):
  if not e:continue
  n=(k+1)*u-e
  assert k<=e<u and n<b and n>=3*e and E*e<=A*n
def parts(T,p,k):
 j=ce(T,p); out=[k]*j;rem=T-j*k
 assert rem>=0
 for i in range(j):
  e=min(rem,p-k);out[i]+=e;rem-=e
 assert rem==0
 return out
counts=[0,0,0,0]
for a in range(5,65):
 for k in {1,(a-3)//2}:
  for eta in {1-k,a-2*k-3}:
   A=k*(a-1)+eta
   p=(A-1)//(k+1)
   if k>=3:p=min(p,(2*k*A)//((2*k+1)*(k+1)))
   for b in [2*a*a,2*a*a+1,2*a*a+(-2*a*a-a+2)%A,3*a*a+17]:
    L,E,r,lo,hi=shapes(a,b,k,eta)
    if lo>hi:continue
    for c in {lo,(lo+hi)//2,hi}:
     S=r*L-c*E
     if L%A==0 or S>=2*a*(A-1):
      check(a,b,k,eta,c,parts((k+1)*c-r,p,k))
      counts[0]+=1
for a in range(5,85):
 A=a-1;p=(a-2)//2
 for b in [a*a+j for j in range(3*a)]:
  L,E,r,lo,hi=shapes(a,b,1,0)
  for c in {lo,(lo+hi)//2,hi-1,hi}:
   if c<lo:continue
   T=2*c-r
   if c<hi:
    check(a,b,1,0,c,parts(T,p,1));counts[1]+=1
   if gcd(L,A)>=3:
    m=A//gcd(L,A);rho=p//m*m;z,t=divmod(T,rho)
    check(a,b,1,0,c,[rho]*z+([t] if t else []));counts[2]+=1
   if a in (5,6,8) and c==hi:
    check(a,b,1,0,c,parts(T,p,1))
for t in [1,3,7,99,10**3+1,10**6+1]:
 a=5*t+2;k=2*t;eta=1-k;A=10*t*t+1;b=50*t*t-5*t+5;c=5*(30*t*t-5*t+3)//2
 L,E,r,lo,hi=shapes(a,b,k,eta)
 assert r*L==c*E and L==5*A and a*a<=b
 p=(A-1)//(k+1);T=(k+1)*c-r
 if t<1000:
  check(a,b,k,eta,c,parts(T,p,k))
 else:
  assert T>=k and p>=2*k-1 and (2*a)*p<b
  assert 5*A*T==A*c
 counts[3]+=1
print("wide quadratic, nonfinal c, gcd gate, perfect-family:",counts)
print("PASS: arithmetic only")
