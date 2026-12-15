#!/usr/bin/env python3
from fractions import Fraction
for n in range(10,10010):
 a,b,c=12,52*n,117*n
 L=a+b-2;N=a*b
 r=(a*b*c+L+c-1)//(L+c);E=N-r;sig=r*L-c*E
 t=max(t for t in range(1,a) if t*(L-t+1)<=E)
 assert r==432*n-25 and E==192*n+25 and sig==95*n-250 and r%6==5 and t==3 and E>t*L
 K=min(k for k in range(1,a) if k*(L-k)>r-1)
 assert K==9
 for m,D,q in [(1,5,3),(2,12,5),(3,18,8)]:
  assert 0< c-L+m and (r*m-sig-1)//(c-L+m)<=D
  assert Fraction(9*m*(L-m),E-D)<q and 9*m-D>=q
 for e in range(1,9):
  z=e*(N-e)-e*(L+1)-(r-e)*(2*K-e+2)
  assert z<=-608*n+244<0
print("10000 exact integer comparisons for the thin-contact family (not a rank computation).")
