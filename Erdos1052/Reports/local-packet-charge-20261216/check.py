from fractions import Fraction as F

def ell(q,x):
    lo,hi=0,x.bit_length()+1
    while lo<hi:
        m=(lo+hi)//2
        if q**m>x:hi=m
        else:lo=m+1
    return lo
for h in range(1,8):
    C=2**h; D0=2*C
    B=lambda D:(8*(h+1)*D)**(2**h-1)
    m0=ell(5,8*D0*B(D0)); D1=D0*5**m0
    A0=ell(5,12*D1*B(D1))
    assert m0<=A0<=(4*h+20)*4**h
    print(h,m0,A0)
count=0
for q in (3,5,7,11):
    for G in (1,2,4,8):
        for r in (3,5,7,11):
            for j in (1,2,3):
                m=G*r**(j-1); D=m*(r-1)
                Q,rem=divmod(q**(m*r)+1,q**m+1)
                assert rem==0 and Q%2==1 and Q%q!=0
                f=F(Q,q**D)
                assert f==F(1+F(1,q**(m*r)),1+F(1,q**m))
                assert F(3,4)<f<1
                for A in (F(1),F(7,5),F(199,100)):
                    S=f*A; T=S*(1+F(1,q**m))
                    assert abs(A-S)<2*F(1,q**m)
                    assert abs(A-T)==A*F(1,q**(m*r))<2*F(1,q**(m*r))
                count+=1
print('PASS',count)
