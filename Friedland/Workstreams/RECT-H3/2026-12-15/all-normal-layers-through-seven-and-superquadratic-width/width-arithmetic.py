"""Exact arithmetic controls, not a tangent-rank experiment."""
from fractions import Fraction as F
from math import factorial, isqrt
def ceil(x): return -(-x.numerator//x.denominator)
assert 10**135>factorial(25)**4
assert F(45,100)*10*F(55,100)*F(999,1000)>F(24,10)
assert F(114,100)*F(227,1000)/1000+F(226,1000)**2/4<F(14,1000)
count=0
for a in [10**15,10**16,10**30]:
  for b in [a*a,2*a*a,a*a*isqrt(a),a**3//10**6]:
    if b>a**3//10**6: continue
    L=a+b-2; B=b-1; N=a*b
    for want in [F(4,a),F(5,a),F(a*a,9*b),F(a*a,8*b)]:
      E0=int(L*(1+want))
      c=((N-E0-1)*L)//(E0+1)+1
      E=N*L//(L+c); D=F(E-L,L)
      if not F(4,a)<=D<=F(a*a,8*b): continue
      C=F(c,c-L); v=F(E,B); delta=v-1; e0=int(a/v)
      assert e0*delta>1 and D<delta<=F(128125,100000)*D
      e=ceil(F(int(e0*delta))/delta)
      t=int(e*v)
      assert e0<=2*e<=2*e0 and e<=t<=a
      assert (e*v-t)/t<F(2001,1000)*delta/a
      assert (1-F(e,t)*(1+C*D))*L>F(55,100)*a
      count+=1
print("superquadratic endpoint controls:",count)
for a in [32000000*10**8,32000000*10**10,32000000*10**20]:
  b=a**3//2000000; L=a+b-2; c=(a-1)*L-a**3//16; E=a*b*L//(L+c)
  assert 4<=a<=b<c<(a-1)*(b-1)
  assert a*a<=b<=a**3//10**6 and F(4,a)<=F(E-L,L)<=F(a*a,8*b)
  assert L<E<2*(L-1)
print("growing-aspect negative-family controls: 3")
nc=[0]*4
for a in [5,6,7,20,100]:
  for b in [4*a,4*a+1,20*a,10**6]:
    for d in range(1,isqrt(b)+1):
      E=a+b-2+d; k,e=divmod(E,d)
      if e==0: nc[0]+=1; continue
      if d==2:
        assert e==1 and k+2<=b and a*b-E>=2*k+2
        nc[1]+=1
      elif e==1:
        assert k>=d>=3 and 2*k+1<=b
        nc[2]+=1
      else:
        q,h=divmod(d-e,e); u=min(a-3,b-d-1)
        assert k>=d and u>=2 and k*u>=e and k>=e+h-1
        assert k+1+k*(q+bool(h))<=b
        nc[3]+=1
print("square-root deficit controls by branch:",nc)
print("PASS: no rank computation")
