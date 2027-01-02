from fractions import Fraction as F
from math import ceil,floor
m=20
def power(q,v):
 p=1
 while p<v:p*=q
 return p
def cb(K):
 vals=[]
 for t in range(K+1):
  a,b=max(t,K-t),min(t,K-t)
  for q in ((2,3) if t==K-t else (3 if t>K-t else 2,)):
   col=power(q,ceil(F(a,b+1))+1)*power(6//q,b+1)
   vals.append((col,F(col)*F(2,3)**t))
 return max(x[0] for x in vals), max(x[1] for x in vals)
for K in range(14,20):
 c,w=cb(K)
 assert c<=72 and w<=32
 print('K',K,'maxcol',c,'normalized',w,'T lower',F(2**K,w))
def pmin(g):return 2**g if g<m else 2**(m-1)*(g-m+2)
def nmin(g,z):return F(2**(min(g,m)-1)) if g<m else F(pmin(g),z)
# use stronger 2^(m-1) when g>=m, from every dimension except one.
def nmin(g,z):return max(F(2**(min(g,m)-1)),F(pmin(g),z))
for G in range(m,2176):
 z=G+1
 assert F(2**(m-2)*(G-G//m-m+3),z*z)>112
 g1=ceil(F(G,2));g2=floor(F(2*G+1,3));gm=ceil(F(3*G,4)-F(1,2))
 for g,h in ((g1,1),(g2,2)):
  v=nmin(g,z)
  guard=(8*2*G if G==20 and h==1 else 18*(2*G if h==1 else 3*G+2))
  # exact selector width at G20 q<=6; general h1 cap q<=8.
  assert v>guard,(G,h,v,guard)
  assert v> (7*2*G+2 if G==20 and h==1 else 9*h*G+9*G+2)
  assert pmin(g)>2*(h+1)*G
  if h==2: assert pmin(g)>3*z*z
  else: assert g>=4
 assert pmin(gm)>2*z*z
 K=min(m,gm)-1
 assert F(2**K,32)>5*G,(G,K)
 assert F(2**K,cb(K)[1])>5*G
print('moderate G=20..2175 exact arithmetic PASS')
assert F(5,9)*F(17,14)**3<1
assert 5*m*F(m+1,m)**3<224
assert F(2**m,48)*F(23,100)*(F(98,100)**2-F(5,8))*F(1000,1001)**3>1500
assert F(2**(m-3),m)*F(82,100)*F(16,289)*F(2176,2177)**2>270
assert F(270*m*2,9*108)>5
K=19
T=F(2**K,32)
jT=F(72*(K-1),2**K)
assert jT<F(1,128)
assert T>=8192 and 2**(K-6)>=547 and F(2**K,800)>=547
assert 26*547+2*(K+1)+192+F(3,2)*jT*T<T
# more exact relative bound for all N/T: T>=16384 and J/T<=jT
assert F(26*547+2*(K+1)+192,T)+F(3,2)*jT<1
assert F(4*(K-1),5*(K-1)+1)>F(79,100)
assert F(2049+17*(K-1),2**K)<F(1,32)
assert F(4097+33*(K-1),2**K)<F(1,32)
assert 2**K>=57344
assert F(2,3)+F(25*547+194*(K+1)+8,2**K)+F(3*(K-1)*(K+1),2*2**K)+F(10,64)<F(11,12)
assert T/8>=555 and 28*jT+1/T<1
print('large uniform/dominant/long exact gates PASS')
