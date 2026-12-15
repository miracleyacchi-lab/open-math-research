from fractions import Fraction as F
from math import factorial, comb
assert F(45,100)*600*F(19,100)*F(124,100)>F(3,2)*41*F(100001,100000)
assert F(822,1000)**2*F(1,300000)<F(2,1000)**2
assert F(827,1000)**2*F(1,200000)<F(2,1000)**2
assert F(45,100)*200*F(9,10)*F(99,100)>F(19,10)*41
assert F(22,100)**40*10**136>factorial(40)
assert F(33,100)**2*50000>70**2
print("exact full-support and shrinking-margin comparisons: PASS")

def budget(a,b,c):
    L=a+b-2
    E=a*b*L//(L+c)
    return L,E,a*b-E

for u in (10**3,10**4,10**5,10**8):
    a,b=4*u**4,16*u**6-2000*u**5
    L=a+b-2
    c=4*u*u*L
    _,E,r=budget(a,b,c)
    Q=F(E,L); eps=F(120,u); zeta=1-Q*b/a**2
    assert a<=b<c<(a-1)*(b-1) and Q>=2
    assert a*eps**4>=10**8 and Q<=eps**2*a/50000 and a*a<=120*Q*b
    assert zeta>=eps and zeta**2 >= 200**2*Q/a
    t=u*u-1
    assert t*L<E<(t+1)*(L-t)
    assert F(b,a)*zeta**2 < 10**12 and F(b,a)**2>a
print("4 negative higher-layer admissibility checks: PASS")

for j in (1,2,10):
    a=10**14*j; b=10000*a; L=a+b-2; c=500000*L
    _,E,r=budget(a,b,c); Q=F(E,L)
    assert L<c<=E and a*a<=120*Q*b<=96*a*a
    assert 2<=Q<=F(a,300000)
print("3 literal dimension checks where full support was possible: PASS")

count=0
for d in (5,6,9):
    a=d+3
    for u in (10**7,10**8,10**10):
        b=u*d-a+2  # gives E=L+d equal to 0 mod d; add two below
        b+=2
        c=(a-1)*b-(a-2)-a*d
        L,E,r=budget(a,b,c)
        assert a<=b<c<(a-1)*(b-1)
        if E!=L+d:
            continue
        m,s=divmod(E,d)
        assert s==2 and a>=s+4
        from math import gcd
        g=gcd(d,s); v=d//g; q=s//g
        assert m-1+v+q<=b and r-q>=v*m+comb(v*s,s)-1
        assert L<E<2*(L-1)
        count+=1
assert count==9
print("9 arbitrary-remainder arithmetic checks: PASS; no tangent ranks sampled")
assert F(144,200)+F(480,40000)<1
assert F(45,100)*F(6,10)*198*F(99,100)>F(129,100)
assert F(96,100)*F(799,1000)/F(36,100)>2*F(100003,100000)
assert F(864,1000)*F(1,200)+F(16,100)<F(165,1000)
print("removed extra gates: exact comparison controls PASS")
assert 1-F(1,10**10)-F(23,20)*(1-F(495,1000)/F(59,20))>F(42,1000)
assert F(45,100)*5000*F(42,1000)*F(86,100)>F(19,10)*F(100001,100000)*41
for j in (10**5,10**6,10**8,10**12):
    a,b=20*j+1,176*j*j+1
    L=a+b-2; c=(8*j-1)*L
    _,E,r=budget(a,b,c); Q=F(E,L)
    assert a*a<=120*Q*b and a*a<Q*b<=F(23,20)*a*a
    assert 2*L<E<3*(L-2) and b*b>a**3 and a<=b<c<(a-1)*(b-1)
print("4 crossing-family exact arithmetic checks PASS")
