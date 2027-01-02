from fractions import Fraction as F
from math import ceil,floor
m=17
def power(q,v):
 p=1
 while p<v:p*=q
 return p
def cb(K):
 vals=[]
 for t in range(K+1):
  a,b=max(t,K-t),min(t,K-t)
  for q in ((2,3) if t==K-t else (3 if t>K-t else 2,)):
   c=power(q,ceil(F(a,b+1))+1)*power(6//q,b+1);vals.append((c,F(c)*F(2,3)**t))
 return max(x[0] for x in vals),max(x[1] for x in vals)
for K in range(11,17):
 c,w=cb(K);assert c<=72 and w<=32
 print('K',K,'maxcol',c,'normalized',w)
def pmin(g):return 2**g if g<m else 2**(m-1)*(g-m+2)
def nmin(g,z):return max(F(2**g if g<m else 2**(m-1)),F(pmin(g),z))
for G in range(m,544):
 z=G+1
 assert F(2**(m-2)*(G-G//m-m+3),z*z)>54
 g1=ceil(F(G,2));g2=floor(F(2*G+1,3));gm=ceil(F(3*G,4)-F(1,2)) if G<=400 else g1
 for g,h in ((g1,1),(g2,2)):
  v=nmin(g,z); special=G<=18 and h==1
  assert v>(8*2*G if special else 18*(2*G if h==1 else 3*G+2))
  assert v>(7*2*G+2 if special else 9*h*G+9*G+2)
  assert pmin(g)>2*(h+1)*G
  if h==2:assert pmin(g)>3*z*z
  else:assert g>=4
 assert pmin(gm)>2*z*z
 K=min(m,gm)-1
 assert F(2**K,32)>(5 if G<=400 else 3)*G
 blocks=max(1,ceil(F(G-G//m,2)-15))
 assert F(2**16,32)*blocks>G*G
print('moderate exact G17..543 PASS')
assert 5*m*F(m+1,m)**3<108 and F(320,3)<108
S=F(31,32)
assert S*(S-F(3,8))*(S-F(3,4))>F(117,1000)
cut=F(3,2)-S
assert 3*(S-F(3,4))*min(F(3,8)*(S-F(3,8)),cut*(S-cut))>F(117,1000)
assert (S-F(3,4))*min((S-cut)*(4*cut+S-F(3,2)),(S-F(3,4))*(3+S-F(3,2)))>F(117,1000)
assert F(2**m,48)*F(117,1000)*F(544,545)**3>317
assert F(2**(m-2),72)*(F(544,4)-15)>5*544
assert F(2**(m-2),72)*(F(544,17)-14)>5*544
assert F(2**(m-3))*F(55,100)*F(16,289)*F(544,545)**2>490
assert 317**2>6**3 and 317**3*545>4*2**4
K=m-1;T=F(2**K,32);jt=F(72*(K-1),2**K)
assert T>=2048 and 28*jt+1/T<1
assert ceil(F(17,16)/(F(1,12)-F(1,512)))*4-1<=55
assert ceil(F(17,16)/(F(1,14)-F(1,1025)))<=16
assert F(26*55+2*(K+1),T)+max(F(512,T),16*jt)<1
assert 38+26*63+2*(K+1)<T
assert F(449,1000)*F(3,10)-F(551,1000)/16>F(1,10)
assert F(11,120)+F(2,2**K*512)<F(1,10)
assert F(512,5)-2>F(1,3)*(F(512,2)+1)*F(7,10)
assert F(17,16*42)<F(1,12)
assert F(11,20)+F(25*55+34+8,2**K)+max(F(512*17,2**K),F(16*(K-1)*17,2**K))+F(10,64)<1
assert F(11,20)+F(25*63+40*(K+1)+8,2**K)+F(10,64)<1
assert F(11,20)+F(2*(K+1)+13,2**K)+max(F(256*17,2**K),F(8*(K-1)*17,2**K))<1
assert F(513+17*(K-1),2**K)<F(1,32)
assert F(1025+33*(K-1),2**K)<F(1,32)
assert F(24*(K-1),29*(K-1)+5)>F(79,100) # D>=4.8J
assert 2**(K-6)>=63 and F(2**K,800)>=63
assert T/8>=151
assert 2*16+1<1025/4 and 3*16+1<1025/4
assert ceil(F(4,14)*65)*2<=38
assert F(4,14)*49+F(13,4)<18
print('large uniform/dominant/long exact gates PASS')
