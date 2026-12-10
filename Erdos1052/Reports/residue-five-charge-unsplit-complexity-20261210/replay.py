from fractions import Fraction as F
from itertools import product
from math import isqrt, prod
from functools import lru_cache
# exact trial division, independent stack traversal; no probable-prime tests
@lru_cache(maxsize=200000)
def prime(n):
 if n<3 or n==5 or n%2==0 or (n!=3 and n%3!=1):return False
 return all(n%d for d in range(3,isqrt(n)+1,2))
def choices(R):
 for flags in product((0,1),repeat=len(R)):
  J=frozenset(r for r,b in zip(R,flags) if b);yield J,prod(J)
def V(n):return F(n+1,n-1)
T=F(2)-F(1,512)
states=[(frozenset(),F(1),5,())];old=1
for m in (6,10,14):
 B=2**m
 zz=F(16,3*2**(m+13))+sum((V(2**h-1)-1 for h in range(m+1,m+13,2) if prime(2**h-1)),F(0))
 stack=[(*s,old) for s in states];out=[];vis=0
 while stack:
  R,f,k,P,lo=stack.pop();vis+=1
  if f>=2:continue
  if f>=T*(1-F(2*(len(R)+k)+4,B)):
   bs=[]
   for r in R:
    b=2*r*(B+1)-1
    for J,A in choices(sorted(R)):
     if r not in J:continue
     h=1
     while A*2**h-1<=B:h+=1
     while A*2**h-1<b:
      p=A*2**h-1
      if prime(p):b=p;break
      h+=1
    bs.append(b)
   if f*prod(map(V,bs))*F(B+2,B)**k/(1-zz)>=T:out.append((R,f,k,P))
  for J,A in choices(sorted(R)):
   for h in range(1,m+2):
    w=0
    while (p:=A*2**h*5**w-1)<=B and (w==0 or k>0):
     if p>lo and prime(p):stack.append(((R-J)|{p},f*F(p+1,p),k-int(w>0),P+(p,),p))
     w+=1
 print(m,vis,len(out),flush=True);states=out;old=B
assert not states
# exact margins and binary closure
q=2*5**7-1; A=1+F(1,5**41)
assert T*V(q)*A < F(2**12,2**11+1)
m=22;t=F(2*m*m+10*m+13,2**m)
assert T*A/(1-t) < F(2**12,2**11+1)
assert q>2**10+1 and 2*5**10-1>2**22
# trial division factorization and closure
def factor(n):
 f={};p=2
 while p*p<=n:
  while n%p==0:f[p]=f.get(p,0)+1;n//=p
  p+=1
 if n>1:f[n]=1
 return f
rows=[]
for a in range(1,11):
 f=factor(2**a+1);X=f.pop(5,0);H=0;P=set();Q=list(f.items())
 while Q:
  p,v=Q.pop()
  if p in P or p in (2,5) or v!=1:break
  P.add(p);f=factor(p+1);H+=f.pop(2,0);X+=f.pop(5,0);Q+=list(f.items())
 else:
  if X>0 and H+(5**X).bit_length()-1==a:rows.append((a,X,H,sorted(P)))
assert rows==[(2,1,0,[]),(6,1,4,[7,13]),(10,2,6,[3,7,41])]
assert F(4,3)*F(q+1,q)*A<F(8,5)
assert F(12,11)*F(14,13)*F(18,17)*F(q+1,q)*A<F(32,25)
assert [a for a in range(100) if pow(2,a,125)==124]==[50]
assert pow(2,100,125)==1 and pow(2,10,41)==40 and pow(2,50,101)==100
print('closure',rows,'exact margins passed')
assert T*V(q)*A*V(4224)<F(4096,2049)
m=24; t=F(2*m*m+10*m+13,2**m)
assert T*A*V(8192)/(1-t)<F(4096,2049)
# Known UPN component tests: classify split bases from all successor factors.
known=[6,60,90,87360,146361946186458562560000]
for n in known:
 fs=factor(n); components={p:p**e for p,e in fs.items()}
 assert prod(x+1 for x in components.values())==2*n
 S={p for p in fs if p!=2 and sum((x+1)%p==0 for x in components.values())>=2}
 U={p:x for p,x in components.items() if p!=2 and p not in S}
 C={p:[q for q,y in U.items() if (x+1)%y==0] for p,x in U.items()}
 assert all(sum(q in c for c in C.values())<=1 for q in U)
 assert all(U[p]>U[q] for p,c in C.items() for q in c)
 L=sum(not c for c in C.values());B=sum(len(c)>1 for c in C.values());K=sum(len(c)==1 and U[p]+1!=2*U[c[0]] for p,c in C.items());R=len(U)-sum(len(c) for c in C.values())
 assert B<=L-R
 print('known',n,'S',sorted(S),'L,B,K,R',L,B,K,R)
for L in range(31):
 for D in range(1,101):
  s=16*(L+1)*D
  assert F(4*L,s*s)+F(4,s)+F(1,4*D)<F(1,D)
print('additional exact margins and 3100 local-event checks passed')
