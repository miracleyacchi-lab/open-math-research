# Exact arithmetic only, n=3,4 exceptional small a. No tensor matrices.
from fractions import Fraction as Q
from math import ceil,floor
def window(H,L,n,D):
    if L==0:return True
    assert H>0 and D>=n
    k,hi=divmod(L,H)
    if k==0:return True
    if hi==0:gap=H
    elif k==1:gap=L//2
    else:gap=L//(k+1)-1
    return gap>=ceil(Q(n*L,D))
for n in (3,4):
    a=2*n+1;P=2*n-1;A=n+1;F=A*P;count=0
    for u in range(a+1,a*a):
        b=3*a*a-4*a+2+2*u
        if b>=4*a*a:break
        for upper in (False,True):
            f=a if upper else P
            K=(b-f)//2
            assert 2*K+f==b and K>A*f
            E=K-n*P;C=n*P+f;T=C+F;h=E+1 if upper else E-1;m=T if upper else T+4
            r=a*h+n*m
            assert r==(a*(b+1)//2 if upper else a*(b+1)//2-1)
            R=E-2*C
            assert ceil(Q(E,T))==2 and 2<=E//C and R>=P and m<h<2*m
            if not upper:
                w=m//2;assert m%2==0
                V=2*m-h
                x1=V//2
                pairs=[(w,x1),(w,V-x1)]
            else:
                v=2*T-E
                if u<=T//2-(P-1):
                    if u%2:w1=T//2;t1=(u+1)//2
                    else:w1=(u-1)*T//(2*u);t1=u//2
                    pairs=[(w1,w1-t1),(T-w1,T-w1-(u+1-t1))]
                elif v>=7:
                    w1=next(w for w in range(ceil(Q(T,3)),floor(Q(2*T,3))+1) if P-1<=w*v%T<=T-P+1)
                    x1=w1*v//T;pairs=[(w1,x1),(T-w1,v-1-x1)]
                else:
                    assert 2<=v<=6
                    if v==2:w1=T-ceil(Q(T+(T//2-3),2));x1=0
                    elif v==3:w1=T//4;x1=0
                    elif v==4:w1=ceil(Q(T+(T//2-3),4));x1=1
                    elif v==5:w1=T//2;x1=2
                    else:w1=ceil(Q(5*T,12));x1=2
                    pairs=[(w1,x1),(T-w1,v-1-x1)]
            assert sum(w for w,x in pairs)==m and sum(x for w,x in pairs)==2*m-h
            for w,x in pairs:
                assert w>=2 and 0<=x<=w
                H=2*w-x;L=A*H
                assert a*H+n*w<=(a-1)*K
                delta=w*E-H*T
                assert (delta<=0 if upper else delta>=0)
                if x==0 or x==w:
                    D=R if x==0 else R+C
                    assert (w*D<=P*L if upper else w*D>=P*L)
                    assert window(H,L,n,D)
                elif upper and x==1:
                    Lr=ceil(Q(C,n));Lc=L-Lr
                    assert P*Lr>=C and P*Lc>=w*R
                    assert H-Lr>=ceil(Q(n*Lc,R))
                elif not upper and x==1:
                    Lr=max(0,L-(w*R)//P);Lc=L-Lr
                    assert Lr<=A and P*Lr<=C and P*Lc<=w*R
                    assert H-1>=ceil(Q(n*Lc,R))
                else:
                    Lr=ceil(Q(x*C,P)) if upper else max(0,L-(w*R)//P);Lc=L-Lr
                    assert Lr>=0 and Lc>=0
                    assert (P*Lr>=x*C and P*Lc>=w*R) if upper else (P*Lr<=x*C and P*Lc<=w*R)
                    assert window(H,Lc,n,R) and window(H,Lr,n,C)
                count+=1
    print(n,'exact actual groups',count,'PASS')
