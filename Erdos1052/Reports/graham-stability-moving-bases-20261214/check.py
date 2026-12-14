from fractions import Fraction as F
from math import isqrt
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
for p,m in [(7,4),(13,2),(13,4),(103,2),(103,4),(61,2),(61,4),(127,2),(127,4),(19,4)]:assert not prime(m*p-1)
for n in [2047,319,49]:assert not prime(n)
g7=F(8,7)*max(F(42,40),F(14,13)*max(F(130,128),F(104,103)*F(824,822)))
g31=F(32,31)*max(F(124,122),F(62,61)*F(488,486))
g127=F(128,127)*F(1016,1014)
assert (g7,g31,g127)==(F(5,4),F(256,243),F(512,507))
C=F(4,3)*g7*g31*g127*F(3072,3071)
assert C==F(671088640,378350271)
def show(k,v):
    assert v<2
    print(k,v)
show('moving_bases',C*F(513,512)/(1-F(2,21))/(1-F(1,75)))
for q in [7,11,13,17,19]:
    s=F(4,3*(q-1)) if q%3==1 else F(2*q+4,3*(q*q-1))
    if q==13:s-=F(1,13)
    show(q,C*F(33,32)*(1+F(1,q*q))/(1-s)/(g7 if q==7 else 1))
R=1/(1-(F(7,36)-F(1,25)-F(1,160)-F(1,10)))
assert R==F(7200,6853)
T=C*R*F(513,512)*F(626,625)
for k,v in [('no3',F(3,4)*F(10,9)),('no19_root3',F(1)),('no19_parent_ge31',F(32,30)),('no7',F(10,9)/g7),('no13_edge',F(10,9)*F(6,5)/g7),('no31',F(10,9)/g31),('no37_edge',F(20,19)*F(76,75))]:show(k,T*v)
for p,a,b in [(31,5,3),(37,36,36),(13,12,4)]:
    assert [next(k for k in range(1,p) if pow(x,k,p)==1) for x in [2,5]]==[a,b]
for q in [5,7,11,13,17,19,23]:
    z=sum((F(2,2**h*q**w) for h in range(1,25) for w in range(1,16) if (pow(2,h,3)*pow(q,w,3))%3==2),F(0))
    assert z<(F(4,3*(q-1)) if q%3==1 else F(2*q+4,3*(q*q-1)))
