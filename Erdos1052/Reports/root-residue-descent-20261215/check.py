from math import prod,gcd
from itertools import product
from fractions import Fraction
def v(n,p):
    assert n
    k=0
    while n%p==0:n//=p;k+=1
    return k
def K(b,c,D,F):
    L=max(b,c);T=3+b*(2*F).bit_length()+c*D.bit_length()
    return 1200*L**2*(35*L)**6*5**L*T
# Synthetic source root products: for any residues connected by same map
# exact elimination holds (without requiring products to be source powers).
n=0
for b,c,h,w in product(range(1,5),range(1,5),range(1,5),range(0,4)):
    M=2**h*5**w
    D,F=3,313
    for z in [0,1,3,M-1]:
        R=D*prod(z+M*i for i in range(1,b+1))
        S=2*F*prod(z+M*i for i in range(b+1,b+c+1))
        assert ((2*F)**b*R**c-D**c*S**b)%M==0
        n+=1
print('exact cross-source elimination controls',n)
# Tests using actual source product expressions (but no claim these are UPNs).
n=0;positive=0
for b,c,a,e in product(range(1,5),range(1,5),range(3,30,2),range(4,77,8)):
  D,F=3,313
  P=D**c*(5**e+1)**b-(2*F)**b
  Q=(2*F)**b*(2**a+1)**c-D**c
  R=(2*F)**b*(2**a+1)**c-D**c*(5**e+1)**b
  assert P%3 and Q%2
  if R:
    h=min(a,v(R,2));w=min(e,v(R,5))
    assert h<=v(P,2) and w<=v(Q,5)
    positive+=h>0 and w>0
  assert v(P,2)<=K(b,c,D,F) and v(Q,5)<=K(b,c,D,F)
  n+=1
print('nonvanishing, truncated congruence and coefficient controls',n,'joint positive',positive)
# Affine/composite and homogeneous equation algebra, unconstrained synthetic values
n=0
for word in product([2,8,20,50],repeat=4):
  M,V=1,0
  for m in word:M,V=m*M,m*V+1
  for r in range(2,7):
    ps=list(range(7,7+2*r,2))
    us=ps.copy()
    for m in word:us=[m*x-1 for x in us]
    assert us==[M*p-V for p in ps]
    assert V%2==1
    if M&(M-1)==0:assert gcd(M,V)==1
    assert Fraction(V,M)>0 and Fraction(V,M)<1
    D,A=3,2**31
    f=D*prod(M*p-V for p in ps)-A*M**r
    for scale in [2,5]:
      assert D*prod(scale*M*p-scale*V for p in ps)-A*(scale*M)**r==scale**r*f
    n+=1
print('affine and homogeneous algebra controls',n)
# The explicit factor 1200 dominates 19*4*7*2=1064.
assert 35**2>20**2*3 and 1200>19*4*7*2
print('K(1,1,3,313)',K(1,1,3,313))
print('PASS')
