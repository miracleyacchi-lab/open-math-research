from fractions import Fraction as F
from functools import lru_cache
from math import isqrt,prod
B=2**20
s=bytearray(b'\1')*(B+2);s[:2]=b'\0\0'
for p in range(2,isqrt(B+1)+1):
 if s[p]:s[p*p::p]=b'\0'*((B+1-p*p)//p+1)
pr=[p for p in range(2,isqrt(B+1)+1) if s[p]]
# Independent prime factorization and sets of all vertex labels.
def odd_children(x):
 n=x+1
 for p in (2,5):
  while n%p==0:n//=p
 c=[]
 for p in pr:
  if p*p>n:break
  while n%p==0:c.append(p);n//=p
 if n>1:c.append(n)
 return c
cl={};leaves=[]
for p in range(7,B+1,6):
 if not s[p]:continue
 c=odd_children(p)
 if not all(q in cl for q in c):continue
 v={p};l=set();ok=True
 for q in c:
  vs,ls=cl[q]
  if v&vs:ok=False;break
  v|=vs;l|=ls
 if not ok:continue
 if not c:l={p};leaves.append(p)
 cl[p]=(frozenset(v),frozenset(l))
assert len(cl)==1673 and len(leaves)==24
# Direct set partition with omitted leaves allowed; not singleton dominance.
vals={p:prod(F(q+1,q) for q in vs)*F(B+1,B-1) for p,(vs,_) in cl.items()}
# Independent weight enumeration by scanning all even smooth labels.
w=F(7,36)
for n in range(10,B+2,10):
 if n%3!=2:continue
 z=n
 for q in (2,5):
  while z%q==0:z//=q
 if z==1:w-=F(2,n)
U=w+F(4,3*B)
assert U==F(12124939,921600000000)
def cap(ban):
 by={}
 for p,(vs,ls) in cl.items():
  if vs&ban:continue
  by[ls]=max(by.get(ls,F(0)),vals[p])
 options={p:[] for p in leaves}
 for ls,v in by.items():
  for p in ls:options[p].append((ls,v))
 @lru_cache(None)
 def f(rem):
  if not rem:return F(1)
  p=min(rem);v=f(rem-{p})
  for ls,x in options[p]:
   if ls<=rem:v=max(v,x*f(rem-ls))
  return v
 # Prune exactly dominated multi-leaf options; all leaves individually legal if their trees are legal.
 for ls,v in by.items():
  if len(ls)>1 and v<=prod(by[frozenset({p})] for p in ls):
   for p in ls:options[p].remove((ls,v))
 return F(4,3)*f(frozenset(leaves))/(1-U)
base=cap(set());assert base<F(20037,10000)
required=[7,13,19,31,37,61,73,79,103,127,157,199,313,397,499]
for p in required:
 v=cap({p});assert v*F(4097,4096)*(1+F(1,5**11))<2
 print(p,float(v))
assert cap({7,13})*F(16,13)*F(129,128)*(1+F(1,5**6))<2
# Independent finite path traversal for general q caps.
def coarse(z):
 def visit(x,path,d):
  if d==3:return [path*F(x+1,x-1)]
  a=path*F(x+1,x)
  out=[a*F(14*x,14*x-2)]
  for k in (2,8):
   y=k*x-1
   if s[y]:out.extend(visit(y,a,d+1))
  return out
 return max(visit(z,F(1),0))
P=F(4,3)*prod(coarse(p) for p in (7,31,127))*F(3072,3071)
assert P==F(52613349376,29841745383)
D={7:F(2,9),11:F(13,180),13:F(4,117)}
# D(11)=1/10-1/36=13/180.
for q,d in D.items():
 capq=P/(coarse(7) if q==7 else 1)/(1-d)*F(q*q+1,q*q)
 assert capq*F(33,32)<2
assert P*F(27,25)*F(290,289)*F(33,32)<2
for a in (2,3,4):
 assert F(2**a+1,2**a)*F(50,49)*F(4,3)*prod(F(p+1,p) for p in (7,13)[:a-2])<2
c3=F(4,3)*max(F(12,11)*max(coarse(43),F(110,108)),F(24,22))
assert c3==F(112,75)
assert P*c3/F(4,3)*F(189,187)*F(127**2+1,127**2)*F(1025,1024)<2
print('base',float(base),'trees',len(cl),'leaves',len(leaves),'tail',U,'PASS')
