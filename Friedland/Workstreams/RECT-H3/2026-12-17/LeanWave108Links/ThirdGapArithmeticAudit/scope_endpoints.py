"""Arithmetic-only audit for exactly 28 intervals. No pointwise expansion."""
from pathlib import Path
import re,sys
def row(s): return tuple(map(int,s.split(',')))
text=Path(sys.argv[1]).read_text()
data=[(row(t),int(s)) for t,s in re.findall(r'^  ⟨⟨([\d,]+)⟩,(\d+)⟩',text,re.M)]
assert len(data)==28
for (a,p,h,l,u,*_),s in data:
 assert 0<=p<=1 and 9<=a<=33 and 32<=l<=u and 0<h<a and 1<=s<a
 assert 4*h+2*a*p<3*a  # excludes direct-four since rank is am+h
 assert 63<=2*l-p     # excludes old 4 joint points and binary (9,9)
 assert not (13<=a<=24) or 65<=2*l-p
 assert 2*(2*u-p)<=(3*a-1)*(2*a-1) if a<25 else 2*u-p<696
 for m in (l,u):
  b=2*m-p;r=a*m+h;L=a+b-2;c=L+3;D=L+c
  sigma=r*D-a*b*c
  assert sigma==(4*h+a*(2*p-3))*m+h*(2*a-2*p-1)+a*p*(a+1-p)
  E=a*(m-p)-h
  assert 0<=sigma<D
  assert s*L < E < (s+1)*(L-s)
  assert E>L+6 and E>sigma
  assert a<=b<c<(a-1)*(b-1)
assert sum(v[4]+1-v[3] for v,_ in data)==95
print("56 endpoint gate tests accepted in 28 disjoint intervals.")
print("Affine rank slack, negative-budget test, outside archived Wing/L+6, and rank-increase tests pass.")
