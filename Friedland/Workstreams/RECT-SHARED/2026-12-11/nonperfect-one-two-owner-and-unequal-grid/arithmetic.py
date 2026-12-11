"""Exact integer gate, no finite enumeration hypothesis."""
from math import gcd
from collections import Counter

def gate(b,c,r,g=None):
    if g is None:g=gcd(r,c)
    assert c%g==r%g==0
    e,n=c//g,r//g;A=3*e-n
    lo2=g;hi2=2*(c+1)//A;lo1=(g+1)//2;hi1=(c+1)//A
    return hi2>=lo2 and (n%2==0 or hi1>=lo1) and (n//2)*lo2+(n%2)*lo1<=b<=(n//2)*hi2+(n%2)*hi1

if __name__=='__main__':
    C=Counter()
    for b in range(5,1001):
        for c in range(b+1,2*b-2):
            r=(3*b*c+b+c)//(b+c+1)
            sig=r*(b+c+1)-3*b*c
            C['all']+=1;C['perfect']+=sig==0
            if not sig:continue
            d=2*b*c%r==0
            u=gate(b,c,r) or gate(c,b,r)
            assert not d or u
            C['nonperfect']+=1;C['divisibility']+=d;C['unequal']+=u;C['additional']+=u and not d
    for m in range(10000):
        b,c,r=35*m+10,40*m+12,56*m+16
        assert r*(b+c+1)-3*b*c==r//2 and 2*b*c%r==0 and b*c%r
        assert gate(b,c,r)
        b,c,r=12*m+9,15*m+12,20*m+15
        assert r*(b+c+1)-3*b*c==2*(4*m+3) and 2*b*c%r
        assert gate(c,b,r)
    print(dict(C))
