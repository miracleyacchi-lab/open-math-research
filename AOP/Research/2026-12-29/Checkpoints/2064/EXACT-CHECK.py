from fractions import Fraction as F
from math import ceil,floor
m=16
def power(q,v):
 p=1
 while p<v:p*=q
 return p
def cb(K):
 vals=[]
 for t in range(K+1):
  a,b=max(t,K-t),min(t,K-t)
  for q in ((2,3) if t==K-t else (3 if t>K-t else 2,)):
   c=power(q,ceil(F(a,b+1))+1)*power(6//q,b+1);T=F(2**(K-t)*3**t,c);vals.append((c,F(c)*F(2,3)**t,T,F(K+t-1,T)))
 return max(x[0] for x in vals),max(x[1] for x in vals),min(x[2] for x in vals),max(x[3] for x in vals)
for K in range(11,16):
 c,w,T,r=cb(K);assert c<=72
 print('K',K,'maxcol',c,'normalized',w,'Tmin',T,'J/T',r)
def pmin(g):return 2**g if g<m else 2**(m-1)*(g-m+2)
def nmin(g,z):return max(F(2**g if g<m else 2**(m-1)),F(pmin(g),z))
for G in range(m,272):
 z=G+1
 assert F(2**(m-2)*(G-G//m-m+3),z*z)>F(107,2)
 g1=ceil(F(G,2));g2=floor(F(2*G+1,3));gm=ceil(F(3*G,4)-F(1,2))
 for g,h in ((g1,1),(g2,2)):
  v=nmin(g,z); special=G<=18 and h==1
  if special:
   assert v/8>=2*G if G==16 else v/8>2*G
   assert v>7*2*G+2
  else:
   assert v>18*(2*G if h==1 else 3*G+2) and v>9*h*G+9*G+2
  assert pmin(g)>2*(h+1)*G
  if h==2:assert pmin(g)>3*z*z
  else:assert g>=4
 assert pmin(gm)>2*z*z
 K=min(m,gm)-1
 assert cb(K)[2]>5*G
 blocks=max(1,ceil(F(G-G//m,2)-14))
 assert cb(15)[2]*blocks>G*G
print('moderate exact G16..271 PASS')
assert 5*m*F(m+1,m)**3<107 and F(320,3)<107
S=F(16,17);cut=F(3,2)-S
assert S*(S-F(3,8))*(S-F(3,4))>F(89,1000)
assert 3*(S-F(3,4))*min(F(3,8)*(S-F(3,8)),cut*(S-cut))>F(89,1000)
assert (S-F(3,4))*min((S-cut)*(4*cut+S-F(3,2)),(S-F(3,4))*(3+S-F(3,2)))>F(89,1000)
assert F(2**m,48)*F(89,1000)*F(272,273)**3>120
assert F(2**(m-2),72)*(F(272,4)-14)>5*272
assert 2048>5*400 and F(2**(m-2),72)*(F(400,17)-13)>5*400
assert F(2**(m-3))*F(24,100)*F(16,289)*F(272,273)**2>108
K=15;T=F(2048);jt=cb(K)[3]
assert jt==F(15,2048) and cb(K)[2]==T
assert ceil(F(17,16)/(F(1,12)-F(1,256)))*4-1<=55
assert ceil(F(17,16)/(F(1,14)-F(1,513)))<=16
assert F(26*55+2*(K+1),T)+max(F(256,T),16*jt)<1
assert 38+26*63+2*(K+1)<T
assert F(449,1000)*F(3,10)-F(551,1000)/16>F(1,10)
assert F(11,120)+F(2,2**K*256)<F(1,10)
assert F(256,5)-2>F(1,3)*(F(256,2)+1)*F(7,10)
assert F(17,16*21)<F(1,12)
assert F(11,20)+F(25*55+32+8,2**K)+max(F(256*16,2**K),F(16*(K-1)*16,2**K))+F(10,64)<1
assert F(11,20)+F(25*63+40*(K+1)+8,2**K)+F(10,64)<1
assert F(257+17*(K-1),2**K)<F(1,32)
assert F(513+33*(K-1),2**K)<F(1,32)
assert F(24*(K-1),29*(K-1)+5)>F(79,100)
assert 2**(K-6)>=63 and T/8>=101 and 28*jt+1/T<1
assert 2*16+1<513/4 and 3*16+1<513/4
assert ceil(F(4,14)*65)*2<=38
print('large uniform/dominant/long exact gates PASS')
