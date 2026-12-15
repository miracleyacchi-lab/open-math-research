#!/usr/bin/env python3
"""Exact baseline inequalities for the residual family; see RESIDUAL.md for monotonicity."""
from math import gcd
s,Q,p,n0=100,211,130,200_000
W=s*(s-1)
def check(n):
    a=Q*s+p
    L=Q*n
    b=L+2-a
    c=Q*(b-n)
    r=a*(b-n)
    E=a*b-r
    Y=E-s*L
    J=L-Y
    q,R=divmod(L,J)
    assert 4<=a<=b<c<(a-1)*(b-1) and r*(L+c)==a*b*c and r*L==c*E
    assert s*L<E<(s+1)*(L-s) and q==2 and 0<R<J
    assert J-R>(q+1)*W and J>2*W and gcd(L,J)<J-W
    assert J<Y<2*J and L//Y==1
    assert Y*Y+2*W*Y>(s//2-1)*L*W
    for d in range(2,s//50+1):
        w=(s+1-d)*(s-d)
        h,rem=divmod(d*L,J)
        assert J-rem>(h+1)*w and not 12*d<=J-d*R<=(d*q+1)*w
    D=s//50
    assert J>(D*q+1)*(s+1-D)*(s-D)
    for m in range(1,s//2+1):
        h,rem=divmod(m*L,Y)
        assert rem>h*W
for n in (n0,n0+1,10*n0,10**12):
    check(n)
print("Four exact samples, including n=200000. The theorem uses analytic monotonicity.")
