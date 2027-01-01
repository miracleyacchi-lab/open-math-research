from math import isqrt,gcd
from sys import argv
def test(cap,fmax,kmax):
    checked=close=0
    for f in range(3,fmax+1):
        for h in range(f+1,cap+1):
            B=1<<h
            M=B>>f
            for t in range(1,1<<(f-2)):
                for k in range(1,min(B,kmax+1)):
                    checked+=1
                    Q=M*(B*((1<<(f-2))-t)-k)
                    if Q<M*M:continue
                    y=isqrt(Q)
                    R=Q-y*y
                    if R<=0 or 4*R>=M or R%2==0:continue
                    close+=1
                    for X in (B//2-y,B//2+y):
                        if not M<X<B or X%2==0:continue
                        u,rem=divmod(k+t*X,R)
                        if rem or u&(u-1) or u<(1<<(2*f+1)):continue
                        d=u.bit_length()-1+h-f
                        D=(1<<d)+1
                        Z=gcd(D,B-X)
                        if Z<k:continue
                        E=(B-X)//Z
                        P=B*(D//Z)-E
                        if P<=D or R%E:continue
                        assert R*P==E*(X*X+M*k)
                        print('candidate',d,h,f,t,k,X,Z,P)
    print(cap,fmax,kmax,checked,close)
test(*map(int,argv[1:]))

# python root.py 256 12 16 -> 256 12 16 7980239 1671
# python root.py 1024 12 1 -> 1024 12 1 2062413 414
