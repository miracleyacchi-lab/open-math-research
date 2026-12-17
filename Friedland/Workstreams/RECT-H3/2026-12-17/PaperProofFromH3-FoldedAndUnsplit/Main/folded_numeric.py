#!/usr/bin/env python3
from fractions import Fraction as F
from math import ceil
rows=[('1.25','2',26,7),('2','4',26,6),('4','5',26,7),('5','6',26,8),('6','6.75',26,9),('6.75','7',27,9)]
C0=lambda Q,U:Q+Q*(1+U)/(Q-1)
for l,r,a,k in rows:
    l,r,a,k=map(F,(l,r,a,k)); b=a*a
    h=ceil(r*(1+(a-2)/b))
    chi=r*(1+(a-2)/b)+1/b
    U=min(F('.54'),chi/(a-2*chi))
    cs=max(C0(l,U),C0(r,U))
    if l==2:cs=max(cs,(2+U)*(1+U)+2)
    cb=(b-k+1)/(b-2*k+2)*(max(C0(l,U),C0(r,U))+(r-1)*(a+k-3)/((1+1/U)*b-(a+k-3)))
    margin=(a-k)*(1-(k*(h+1)+h)/b)-h*(k-1-l)
    assert h+1<=k<=a and b>=k*(h+1) and margin>0
    assert k>cs and k>cb
    print(f'{l}..{r}: h={h}, scalar margin={float(k-max(cs,cb)):.7f}, row margin={float(margin):.7f}')
Q=F(7);s=F('1.54')*Q/(Q-1)+F('.112')*(Q-1)/Q
assert s+(Q+2)*(Q+s)/(16*Q*Q-2*Q-4)<F('1.998')
assert F('1.25')/(F('2.85')-F('1.25')/28)/4<F('.112')
p=F(7)
assert (p*p+6*p+7)/(16*p*p)<=F(1,8)
assert (p*p+7*p+11)/(16*p*p)<F('.14')
assert F(7,8)*(3*p-2)>2*(p+1) and F('.86')*(3*p-3)>F('1.25')*(p+2)
print('Q >= 7: strict upper margin',float(2-s-(Q+2)*(Q+s)/(16*Q*Q-2*Q-4)))
