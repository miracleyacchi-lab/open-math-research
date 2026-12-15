from fractions import Fraction
from math import ceil
import json

def resonance(m):
    a=m+1
    D=m*(m+1)*(m-2)//4
    bmin=(D-m+3)//2
    b=bmin+(2-bmin)%m
    L=b+m-1
    E=2*b+m-2
    r=a*b-E
    c=(m-1)*b//2+(m*m-3*m)//4
    s=r*L-c*E
    p=(m-1)//2
    T=2*c-r
    assert b>=a*a and b<c<m*(b-1)
    assert ceil(Fraction(a*b*c,L+c))==r
    assert c==r*L//E and E-L==b-1
    assert 0<=s<2*m and T==m*p-2
    assert m*m-T>2*m and (T+p-1)//p==m
    return [a,b,c,s,m*m-T]
res=[resonance(m) for m in range(11,20000,4)]
print(json.dumps({'status':'PASS','resonance_profiles':len(res),'first_profile':res[0],'last_profile':res[-1]}))
