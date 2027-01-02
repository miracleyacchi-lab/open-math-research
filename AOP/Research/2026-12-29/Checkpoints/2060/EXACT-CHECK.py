from fractions import Fraction as F
from math import ceil,floor
m=18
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
for K in range(12,18):
 c,w=cb(K);assert c<=72 and w<=32
 print('K',K,'maxcol',c,'normalized',w)
def pmin(g):return 2**g if g<m else 2**(m-1)*(g-m+2)
def nmin(g,z):return max(F(2**g if g<m else 2**(m-1)),F(pmin(g),z))
for G in range(m,1088):
 z=G+1
 assert F(2**(m-2)*(G-G//m-m+3),z*z)>56
 g1=ceil(F(G,2));g2=floor(F(2*G+1,3));gm=ceil(F(3*G,4)-F(1,2)) if G<=800 else g1
 for g,h in ((g1,1),(g2,2)):
  v=nmin(g,z); special=G==18 and h==1
  assert v>(8*2*G if special else 18*(2*G if h==1 else 3*G+2))
  assert v>(7*2*G+2 if special else 9*h*G+9*G+2)
  assert pmin(g)>2*(h+1)*G
  if h==2:assert pmin(g)>3*z*z
  else:assert g>=4
 assert pmin(gm)>2*z*z
 K=min(m,gm)-1
 assert F(2**K,32)>(5 if G<=800 else 3)*G
 blocks=max(1,ceil(F(G-G//m,2)-16))
 assert F(2**17,32)*blocks>G*G
print('moderate exact all G18..1087 PASS')
assert 5*m*F(m+1,m)**3<112 and F(320,3)<112
assert F(98,100)*F(605,1000)*F(23,100)>F(131,1000)
assert 3*F(23,100)*min(F(375,1000)*F(605,1000),F(52,100)*F(46,100))>F(131,1000)
assert F(23,100)*min(F(46,100)*F(156,100),F(23,100)*F(248,100))>F(131,1000)
assert F(2**m,48)*F(131,1000)*F(1088,1089)**3>710
assert F(31,32)**2*710>24**2
assert 710**2>76**3 # h2 >38z
assert 710**3*1089>4*(5*72)**4
assert F(1088,8)**3>18*(2*1088+1)
assert F(1088,8)**4>18*(3*1088+2)
assert F(2**(m-3),m)*F(7,10)*F(16,289)*F(1088,1089)**2>70
assert F(70*m*2,9*72)>3.5
K=17; T=F(2**K,32);jt=F(72*(K-1),2**K)
assert T>=4096 and 28*jt+1/T<1
assert ceil(F(2112,1024//12))*4-1<=103
assert ceil(F(33*64,1)/(F(4*64,3)-1))*4-1<=103
assert F(26*103+2*(K+1)+512,T)+8*jt<1
assert 70+26*139+2*(K+1)<T
assert 2**(K-6)>=139 and F(2**K,800)>=139
assert F(449,1000)*F(3,10)-F(551,1000)/16>F(1,10)
assert F(11,120)+F(2,2**K*1024)<F(1,10)
assert F(1024,5)-2>F(1,3)*(F(1024,2)+1)*F(7,10)
assert F(17,16*85)<F(1,12)
assert F(11,20)+F(25*103+(512+2)*(K+1)+8,2**K)+F(8*(K-1)*(K+1),2**K)+F(10,64)<1
assert F(11,20)+F(25*139+72*(K+1)+8,2**K)+F(10,64)<1
assert F(11,20)+F((3*1024//12+2)*(K+1)+13,2**K)+F(4*(K-1)*(K+1),2**K)<1
assert F(4*(K-1),5*(K-1)+1)>F(79,100)
assert F(1025+17*(K-1),2**K)<F(1,32)
assert F(2049+33*(K-1),2**K)<F(1,32)
assert T/8>=301
assert ceil(F(17*2049,16)/(2049//32))<=35
print('large uniform/dominant/long exact gates PASS')
