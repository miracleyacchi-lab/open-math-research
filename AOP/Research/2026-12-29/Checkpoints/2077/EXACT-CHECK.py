from fractions import Fraction as F
from math import ceil,floor
m=14
def powc(q,v):
 p=1
 while p<v:p*=q
 return p
def cb(K):
 vals=[]
 for t in range(K+1):
  a,b=max(t,K-t),min(t,K-t)
  for q in ((2,3) if t==K-t else (3 if t>K-t else 2,)):
   c=powc(q,ceil(F(a,b+1))+1)*powc(6//q,b+1);T=F(2**(K-t)*3**t,c);vals.append((c,T,F(K+t-1,T)))
 return max(x[0] for x in vals),min(x[1] for x in vals),max(x[2] for x in vals)
for K in range(10,14):print('K',K,cb(K))
for G in range(16,136):
 best=None
 for d in range(1,G//m+1):
  for a in range(d,G-(m-1)*d+1):
   A=a+1;J=G-A
   if A>=4*J:continue
   for b in range(d,a+1):
    S=G-a-b-d;n=m-3
    if not n*d<=S<=n*b:continue
    e=S-n*d
    if b==d:v=(d+1)**n
    else:
     k,r=divmod(e,b-d);v=(b+1)**k*(d+1)**(n-k-(r>0))*(d+1+r if r else 1)
    val=A*(b+1)*v
    best=val if best is None else min(best,val)
 assert best is not None and F(best,(G+1)**2)>F(160,3),(G,best)
print('moderate exact sorted product min A<4J G16..135 PASS')
def pmin(g):return 2**g if g<m else 2**(m-1)*(g-m+2)
def nmin(g,z):return max(F(2**g if g<m else 2**(m-1)),F(pmin(g),z))
for G in range(m,136):
 z=G+1
 # check each actual H small, so low-G binary exception exact
 for h in (1,2):
  for H in range(h*G+1,(h+1)*G):
   g=H//(h+1)
   v=nmin(g,z)
   if G<=18 and v<18*(H+1):
    q=(H+1-1).bit_length() # ceil log2(H+1)
    cc=powc(2,q+1)
    assert v/cc>=H and v>(q+1)*H+2,(G,H,g,v,q,cc)
   else:
    assert v>18*(H+1) and v>9*H+2,(G,H,g,v)
   assert pmin(g)>2*H
   if h==2:
    if g<m:assert pmin(g)>3*(1+g+g*(g-1)//2)
    else:assert pmin(g)>3*z*z
   else:assert g>=4
 gm=ceil(F(3*G,4)-F(1,2)) if G<128 else ceil(F(G,2));K=min(m-1,gm)
 assert cb(K)[1]>(4 if G<128 else 2)*G and nmin(gm,z)>m*(4 if G<128 else 2)*G+G,(G,K,gm,cb(K),nmin(gm,z))
 assert pmin(gm)>2*z*z
 blocks=max(1,ceil(F(G-G//m,2)-12))
 assert (F(160,3)*z*z/36>G*G if G>=16 else cb(13)[1]>G*G)
print('moderate actual small/medium/huge PASS')
# exact low G small C seam accepted CP1304
for G,P,lo in ((14,16384,2),(15,24576,3)):
 for C in range(lo,3*G+1):
  if P*C>=5*(G+C)**3:continue
  assert C>=3 and G==14 and 35<=C<=42
  assert F(P,G+C)>=ceil(F(3*G,2))+1
  assert F(P*(C-1),(G+1)*(G+C))>=3*G+3
  assert F(P*(C-2),G+C)>=max(ceil(F(3*G,2))+3,2*G+1)
  assert G*(G-1)//2>=2*G-1
# large non-dominant
S=F(122,136);cut=F(3,2)-S
assert S*(S-F(3,8))*(S-F(3,4))>F(51,1000)
assert 3*(S-F(3,4))*min(F(3,8)*(S-F(3,8)),cut*(S-cut))>F(51,1000)
assert (S-F(3,4))*min((S-cut)*(4*cut+S-F(3,2)),(S-F(3,4))*(3+S-F(3,2)))>F(51,1000)
assert F(2**m,48)*F(51,1000)*F(136,137)**3>17
assert 17**2>6**3 and F(2**(m-2),36)*(F(136,4)-12)>5*136
assert F(2**(m-2),36)*(F(136,5)-11)>5*136
assert F(2**(m-3))*F(59,100)*F(4,25)*F(136,137)**2>180
# intermediate
K=13;T=F(512);jt=cb(K)[2]
assert jt==F(13,512) and cb(K)[1]==T
assert F(2**(m-2))*F(2,12)*F(8,81)*F(60,61)**2>5*F(29,10)**3/F(19,10)
assert 18*jt<1
assert F(10,29)+F(14*18*12,2**K)+F(2,2**K)<1
assert F(20,29)*F(4,3)*(1+F(2,60))+F(4,2**K)*(1+F(26,36))<1
assert F(18,31)-F(9*12+1,2**K)>F(10,29)+F(2,2**K)
# long A*=8J
R=F(29,16) # normal G0/W
assert F(497,1000)*F(2,5)-F(503,1000)/8>F(2*13*502,100*1000)+F(2,8192*96)
assert F(497,1000)*F(53,100)-F(503,1000)/8>F(2*3*502,16*1000)+F(1004,1000*96)+F(2,8192*96)
assert F(3,4)*(F(96,5)-2)>F(1,2)*(F(2*96,5)+1)*F(3,5)
assert F(9,8)/(F(13,100)-F(1,96))<F(96,10)
assert F(53,100)*(1-F(0))>0
assert F(33,100)*96/4>6
assert ceil(F(9,8)/(F(13,100)-F(1,96)))<=10
# for ordinary L0 product>=G / product<G with min>=2:
assert (26*3+28+R+2)/T + 2*R*F(7,4)*F(208,100)*jt<1
assert F(502,1000)+(45*3+22+(R+4)*14)/2**K+2*R*F(7,4)*F(208,100)*12*14/2**K<1
assert (26*11+28+R*F(7,4)*18+R+2)/T+R*F(7,4)*F(208,100)*jt<1
assert F(502,1000)+(45*11+22+(R*F(7,4)*18+R+4)*14)/2**K+R*F(7,4)*F(208,100)*12*14/2**K<1
R1=F(159,66) # (.67+.125)/.33
assert (26*13+28+3*R1+2)/T+3*R1*jt<1
assert (26*3+28+2*R1*F(13,12)+2)/T+6*R1*F(13,12)*jt<1
assert F(502,1000)+(45*13+22+(3*R1+4)*14)/2**K+3*R1*12*14/2**K<1
assert F(502,1000)+(45*3+22+(2*R1*F(13,12)+4)*14)/2**K+6*R1*F(13,12)*12*14/2**K<1
assert ceil(F(9,8)/(F(1,6)-F(1,193)))<=7
assert 40+26*15+28<T
assert T/8>=36 and 28*jt+1/T<1
print('all large/long gate arithmetic PASS')
