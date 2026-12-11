from math import gcd
from collections import Counter
for h in range(1,10001):
    k=10*h+1;d=5;M=14;n=7*k+2;e=2*n+M;t=2*k+2;g=(3*k+2)//d;N=(21*k+34)//d
    b=g*e;c=N*t;r=d*g*N
    assert 3*k+2==d*g and 3*n+2*M==d*N and d<=min(n,k+2)
    assert M*k-2*n+d==1 and 2*(n-d)>M*(k-1)
    assert 5<=b<c<2*(b-1) and r*(b+c+1)-3*b*c==g*N<b+c+1
    assert 2*b*c%r and 3*b*c%r
    k=34*h+5;d=17;M=38;n=19*k+8;e=2*n+M;t=2*k+2;g=(3*k+2)//d;N=(95*k+154)//d
    b=g*e;c=N*t;r=d*g*N
    assert 3*k+2==d*g and 5*n+3*M==d*N and d<=min(n,k+2)
    assert M*k-2*n+d==1 and 2*(n-d)>M*(k-1)
    assert 4<=b<c<3*(b-1) and r*(b+c+2)-4*b*c==18*g*N<b+c+2
    assert 2*b*c%r and 3*b*c%r
print("20000 new-family arithmetic controls")
C=Counter()
for b in range(5,1001):
    for c in range(b+1,2*(b-1)):
        r=(3*b*c+b+c)//(b+c+1);sig=r*(b+c+1)-3*b*c
        if 3*b*c%r:continue
        C["div3"]+=1;assert sig in (0,r)
        if 2*b*c%r==0:continue
        if not sig:C["already perfect"]+=1;continue
        C["nonperfect not div2"]+=1
        R=r//3;g=gcd(R,c);N=R//g;e=c//g;t=b//N
        assert r%3==0 and b%N==0 and gcd(e,N)==1
        q=3*N;p=3*g;n=2*e-q;l=2*t-p;S=q*t+p*e+3-3*e*t
        assert n>=3 and l>=1 and sig==g*N*S==r and S==3
        C["interior" if l>=3 else "l=1" if l==1 else "l=2 odd" if t%2 else "l=2 even"]+=1
print(dict(C))
