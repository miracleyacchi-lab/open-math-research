from fractions import Fraction as F
from math import isqrt
from array import array
import sys
T=2000000; S=10**12

def ceil(x):return -(-x.numerator//x.denominator)
def logup(p):return ceil(S*sum((F((-1)**(j+1),j*p**j) for j in range(1,8)),F(0)))
spf=array('I',range(T+2))
for i in range(2,isqrt(T+1)+1):
 if spf[i]==i:
  for j in range(i*i,T+2,i):
   if spf[j]==j:spf[j]=i

def fact(n):
 d={}
 while n>1:
  p=spf[n];d[p]=d.get(p,0)+1;n//=p
 return d
C={}
for p in range(7,T+1,6):
 if spf[p]!=p:continue
 f=fact(p+1);d=tuple(q for q in f if q not in (2,5))
 if any(f[q]>1 or q not in C for q in d):continue
 C[p]=d
L={p:logup(p) for p in C}
B=F(0);pr=[p for p in range(3,1001) if spf[p]==p]
for h in range(1,61):
 for w in range(31):
  v=2**h*5**w
  if v>T+1 and all((v-1)%p for p in pr):B+=F(4,v)
B+=F(5,2**60)+F(5,5**31)
TAIL=ceil(S*B)
LOW=(S*(2*sum((F(1,(2*j+1)*3**(2*j+1)) for j in range(12)),F(0))-F(1,2**16)-F(1,5**8)))
LOW=LOW.numerator//LOW.denominator

def calc(omit=None,owner={}):
 A={}
 for p,cs in C.items():
  if p==omit or any(c not in A for c in cs) or any(c in owner and owner[c]!=p for c in cs):continue
  A[p]=cs
 dp={};up={p:[] for p in A}
 for p,cs in A.items():
  for c in cs:up[c].append(p)
 for p in reversed(A):dp[p]=L[p]+max([ceil(F(2*S,max(T,2*p-2)))]+[dp[q] for q in up[p]])
 return logup(3)+TAIL+sum(dp[p] for p in A if not A[p])+ceil(F(2*S,T)),len(A)

if __name__=='__main__':
 print('T',T,'C',len(C),'tail',TAIL,'low',LOW)
 assert calc()[0]-logup(3)-ceil(F(2*S,T)) < LOW # if 3 absent
 # Independently re-establish all old forced vertices, without prior owners.
 core=[7,13,19,31,37,61,73,79,103,127,157,199,313,397,499]
 for p in core:
  u,_=calc(p);assert u<LOW,(p,u);print('core',p,u)
 owner={7:13,13:103,19:37,31:61,37:73,79:157,157:313,199:397,313:0}
 for p in (487,997,1279):
  u,_=calc(p,owner);assert u<LOW,(p,u);print('new',p,u)
  for c in C[p]:owner[c]=p
 print('base after reservations',calc(owner=owner),'owners',owner)
 assert C[487]==(61,) and C[997]==(499,) and C[1279]==()
 assert pow(2,639,1279)==pow(5,639,1279)==1
 # Source collision witnesses: (source, seed exponent, prime, reserved child, owner)
 witnesses=[(2,859,4045891,499,997),(2,18229,6453067,61,487),
            (2,27361,1313329,61,487),(5,4*1289,30937,499,997),
            (5,4*4057,973681,61,487),(5,4*5399,1295761,61,487),
            (5,4*6011,288529,61,487)]
 def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
 for q,b,p,c,o in witnesses:
  assert prime(p) and p!=o and (p+1)%c==0 and pow(q,b,p)==p-1
  print('source collision',q,b,p,c,o)
 print('PASS')
