from fractions import Fraction as F
from math import ceil,floor
m=15
def power(q,v):
 p=1
 while p<v:p*=q
 return p
def cb(K):
 vals=[]
 for t in range(K+1):
  a,b=max(t,K-t),min(t,K-t)
  for q in ((2,3) if t==K-t else (3 if t>K-t else 2,)):
   c=power(q,ceil(F(a,b+1))+1)*power(6//q,b+1);T=F(2**(K-t)*3**t,c);vals.append((c,T,F(K+t-1,T)))
 return max(x[0] for x in vals),min(x[1] for x in vals),max(x[2] for x in vals)
for K in range(10,15):print('K',K,cb(K))
def pmin(g):return 2**g if g<m else 2**(m-1)*(g-m+2)
def nmin(g,z):return max(F(2**g if g<m else 2**(m-1)),F(pmin(g),z))
for G in range(m,136):
 z=G+1
 for d in (1,G//m):
  assert F((d+1)**(m-2)*(G-(m-1)*d+1),z*z)>F(107,2)
 g1=ceil(F(G,2));g2=floor(F(2*G+1,3));gm=ceil(F(3*G,4)-F(1,2))
 for g,h in ((g1,1),(g2,2)):
  v=nmin(g,z); special=G<=18 and h==1
  if special:
   assert v/8>=2*G if G<=16 else v/8>2*G
   assert v>7*2*G+2
  else:
   assert v>18*(2*G if h==1 else 3*G+2) and v>9*h*G+9*G+2
  assert pmin(g)>2*(h+1)*G
  if h==2:assert pmin(g)>3*z*z
  else:assert g>=4
 assert pmin(gm)>2*z*z
 K=min(m-1,gm)
 assert cb(K)[1]>5*G
 blocks=max(1,ceil(F(G-G//m,2)-13))
 assert cb(14)[1]*blocks>G*G
print('moderate G15..135 PASS')
assert 5*m*F(m+1,m)**3<107 and F(320,3)<107
S=F(121,136);cut=F(3,2)-S
assert S*(S-F(3,8))*(S-F(3,4))>F(46,1000)
assert 3*(S-F(3,4))*min(F(3,8)*(S-F(3,8)),cut*(S-cut))>F(46,1000)
assert (S-F(3,4))*min((S-cut)*(4*cut+S-F(3,2)),(S-F(3,4))*(3+S-F(3,2)))>F(46,1000)
assert F(2**m,48)*F(46,1000)*F(136,137)**3>30
assert F(2**(m-2),36)*(F(136,4)-13)>5*136
assert F(2**(m-2),36)*(F(136,5)-12)>5*136
assert F(2**(m-3))*F(55,100)*F(4,25)*F(136,137)**2>350
K=m-1;T=F(1024);jt=cb(K)[2]
assert jt==F(7,512) and cb(K)[1]==T
# intermediate long dominant 4J<=A<16J
assert F(2**(m-2))*F(2,13)*F(16,289)*F(65,66)**2>F(135,2)
assert 34*jt<1
assert F(1,3)+F(15*34*13,2**K)+F(2,2**K)<1
assert F(2,3)*F(4,3)*(1+F(2,65))+F(4,2**K)*(1+F(28,39))<1
assert F(39,67)-F(17*13+1,2**K)>F(1,3)+F(2,2**K)
# long A*=16J >=208
assert ceil(F(17,16)/(F(1,12)-F(1,208)))*2+1<=29
assert ceil(F(17,16)/(F(1,14)-F(1,417)))<=16
assert F(26*29+2*(K+1),T)+16*jt<1
assert 38+26*33+2*(K+1)<T
assert F(449,1000)*F(3,10)-F(551,1000)/16>F(1,10)
assert F(11,120)+F(2,2**K*208)<F(1,10)
assert F(208,5)-2>F(1,3)*(F(208,2)+1)*F(7,10)
assert F(17,16*17)<F(1,12)
assert F(11,20)+F(25*29+30+8,2**K)+F(16*(K-1)*15,2**K)+F(10,64)<1
assert F(11,20)+F(25*33+40*(K+1)+8,2**K)+F(10,64)<1
assert F(1+17*(K-1),2**K)<F(1,32)
assert F(1+33*(K-1),2**K)<F(1,32)
assert F(24*(K-1),29*(K-1)+5)>F(79,100)
assert 2**(K-6)>=33 and T/8>=51 and 28*jt+1/T<1
assert 3*16+1<417/4
assert ceil(F(4,14)*65)*2<=38
print('large nondominant/dominant/intermediate/long exact gates PASS')
