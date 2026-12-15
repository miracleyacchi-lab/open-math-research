"""Exact finite arithmetic checks; no tangent-rank claim."""
from fractions import Fraction
from math import ceil,floor
ct=0
for k in range(2,101):
  for a in range(4*k+8,4*k+16):
    for eta in set(list(range(1-k,a-2*k-3,max(1,k//5)))+[a-2*k-4]):
      g=a-2*k-3-eta
      b=ceil(100*a*a*max(1,Fraction(k,g)))
      L=a+b-2;al=k*(a-1)+eta
      x=Fraction(al,k+1);p=floor(x/4)
      assert p>=k
      lo=Fraction(b,8*(k+1))-1
      assert g*lo>2*al
      ns=[]
      for e in [p,p+1]:
       for u in [L*e//al,ceil(Fraction(L*e,al))]:
        n=(k+1)*u-e;h=n-u
        assert u>=lo and h-g>=lo and b-n>=a-k-3
        assert u>e
        ns.append(n)
      assert 2*max(ns)+1<=b
      ct+=1
print('Higher affine geometry: ',ct,'exact arithmetic profiles PASS')
