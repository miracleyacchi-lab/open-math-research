from fractions import Fraction as F
from math import ceil,floor
m=19
def power(q,v):
 p=1
 while p<v:p*=q
 return p
def cb(K):
 vals=[]
 for t in range(K+1):
  a,b=max(t,K-t),min(t,K-t)
  for q in ((2,3) if t==K-t else (3 if t>K-t else 2,)):
   c=power(q,ceil(F(a,b+1))+1)*power(6//q,b+1)
   vals.append((c,F(c)*F(2,3)**t))
 return max(x[0] for x in vals),max(x[1] for x in vals)
for K in range(13,19):
 c,w=cb(K);assert c<=72 and w<=32
 print('K',K,'maxcol',c,'normalized',w)
def pmin(g):return 2**g if g<m else 2**(m-1)*(g-m+2)
def nmin(g,z):return max(F(2**(min(g,m)-1)),F(pmin(g),z))
for G in range(m,2176):
 z=G+1
 assert F(2**(m-2)*(G-G//m-m+3),z*z)>56
 g1=ceil(F(G,2));g2=floor(F(2*G+1,3));gm=ceil(F(3*G,4)-F(1,2)) if G<=1600 else g1
 for g,h in ((g1,1),(g2,2)):
  v=nmin(g,z)
  special=G<=20 and h==1
  assert v>(8*2*G if special else 18*(2*G if h==1 else 3*G+2))
  assert v>(7*2*G+2 if special else 9*h*G+9*G+2)
  assert pmin(g)>2*(h+1)*G
  if h==2:assert pmin(g)>3*z*z
  else:assert g>=4
 assert pmin(gm)>2*z*z
 K=min(m,gm)-1
 assert F(2**K,32)>(5 if G<=1600 else 3)*G
 blocks=max(1,ceil(F(G-G//m,2)-17))
 assert F(2**18,32)*blocks>G*G
print('all moderate exact G19..2175 PASS')
assert 5*m*F(m+1,m)**3<112 and F(320,3)<112
assert F(99,100)*F(615,1000)*F(24,100)>F(1434,10000)
assert 3*F(24,100)*min(F(375,1000)*F(615,1000),F(51,100)*F(48,100))>F(1434,10000)
assert F(24,100)*min(F(48,100)*F(153,100),F(24,100)*F(249,100))>F(1434,10000)
assert F(2**m,48)*F(1434,10000)*F(2176,2177)**3>1500
assert F(2**(m-3),m)*F(82,100)*F(16,289)*F(2176,2177)**2>150
assert F(150*m*2,9*108)>5
K=18
T=F(2**K,32);jt=F(72*(K-1),2**K)
assert jt<F(1,128)
assert F(2048,35)<T/128 and F(16,35)*jt<F(1,128)
assert ceil(F(4224,2048//35))*4-1<=295
assert ceil(F(33*128,1)/(F(16*128,35)-1))*4-1<=295
assert F(26*295+2*(K+1),T)+F(6*2048,35*T)+F(96,35)*jt<1
assert F(4,105)+F(2,2**K*2048)<F(1,25)
assert T>=8192 and 2**(K-6)>=295 and F(2**K,800)>=295
assert F(4*(K-1),5*(K-1)+1)>F(79,100)
assert F(2049+17*(K-1),2**K)<F(1,32)
assert F(4097+33*(K-1),2**K)<F(1,32)
assert T/8>=303 and 28*jt+1/T<1
print('large uniform/dominant/linear macro PASS')
