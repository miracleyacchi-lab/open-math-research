"""Pure Python replay of the two perfect-family arithmetic proofs; not a geometric rank test."""
from math import gcd, isqrt

def check(m,s,n,which):
    C=m*(m-1);a=(m*(s+1)+1)*n-m;k=(s+1)*n-2
    d=a*(a-2)-(k+1)*C;h=(s+1)*d;b=h-a+2;c=k*h;r=k*(m*h+d-C)
    assert 3*m<=a<=b<=c<=(a-1)*(b-1) and c<=r<=a*b-h
    assert r*(h+c)==a*b*c and r//c==m and d>C
    assert d==(a-m)*(b-m)-(r-m) and d-h+2*m<0
    q=r-m*c;e=c-(s+1)*q
    assert 0<q<c and (s+1)*m+1<=a and (s+1)*d==h
    assert e>0 and e%2==0 and e*d==c*C
    def exact(D):
        return D%C==0 or (gcd(D,C)==C//2 and isqrt(2*C+1)**2==2*C+1)
    assert exact(2*d) and not exact(d)
    if which==1:
        assert d%C==C//2 and d%2==1
        L=2*d//C
    else:
        assert m==4 and d%12==3
        L=(d+3)//6
    assert b-2*m>=m*L and c>=L+2*(m-1)

if __name__=='__main__':
    A=B=0
    for m in range(3,102):
        if m%4 not in (2,3):continue
        C=m*(m-1)
        for j in range(1,21):check(m,m-2,m+C//2+j*C,1);A+=1
    for n in range(3,2002,2):check(4,1,n,2);B+=1
    print('PERFECT_FAMILY_ARITHMETIC_PASS',A,B)
