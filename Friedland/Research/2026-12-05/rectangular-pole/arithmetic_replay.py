"""Exact arithmetic replay; geometric proof in PROOF.md, not a rank certificate."""
from math import gcd
n=0
for e in range(2,60):
    for D in range(e+1,e+100):
        for k in range((D-e-1)//2+1):
            a=D-e+2;p=2*e-1+e*k;q=D*(D-e-k)+1
            assert a+D*p+e*q-2==a*D*e
            assert p*q*(a+D*p+e*q-2)==a*(D*p)*(e*q)
            n+=1
for d in range(3,10003):
    D=3*d-2;e=d;k=d-2;a=D-e+2;p=2*e-1+e*k;q=D*(D-e-k)+1
    b,c=D*p,e*q;r=p*q
    assert (a,p,q)==(2*d,d*d-1,3*d*d-2*d+1)
    assert a<=b<=c<=(a-1)*(b-1)
    assert r*(a+b+c-2)==a*b*c
    assert (a//gcd(a,r),b//gcd(b,r),c//gcd(c,r))==(d if d%2 else 2*d,3*d-2,d)
print("general",n,"family",10000)
