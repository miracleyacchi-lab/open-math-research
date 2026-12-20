#!/usr/bin/env python3
"""HIGHER exact named boundary witness; not a candidate list for unidentified 27."""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import runpy

orig = runpy.run_path(str(Path(__file__).with_name("higher-pinned.py")))
a,b,E=88,350,1050
L=a+b-2
R=a*b-E
f=E-L
lo=max(L+1,(R-1)*L//(E+1)+1)
hi=min((a-1)*(b-1)-1,R*L//E)
Q=Fraction(E,L)
assert 4<=a<=b and b<lo<=hi<(a-1)*(b-1)
assert all((a*b*c+L+c-1)//(L+c)==R for c in range(lo,hi+1))
assert 2*b<E<=3*b and 9<f and L<f*f-2*f and lo>L
assert 4*a>b and Q>=Fraction(5,4)
k=7
T0=orig['reserve'](a,b,E,k)
assert T0==(4,13,0)
for c in range(lo,hi+1):
    D=c-L
    den=L*f*D
    C1=E*E*D
    C=max(C1,E*f*D+c*L*L,L*f*D+f*f*c+L*L*D)
    # k=7 passes even the original ordinary (unrefined) charge.
    assert k*den>=C
    assert k*den*(b-2*k+2)>=C*(b-k+1)
print(f'a={a} b={b} E={E} L={L} R={R} f={f} c=[{lo},{hi}] Q={Q}')
print(f'general k={k}, (h,p0,t)={T0}; original ordinary routes exact at every c')
sq=isqrt(4*b-1)+1
print(f'forced (inapplicable) sqrt k={sq}: reserve={orig["reserve"](a,b,E,sq)}')
print('Scope: arithmetic comparison of named witness only; no Lean or GridSpan claim.')
