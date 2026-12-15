"""Verify numeric margins and extremal controls for both effective higher-layer results."""
from fractions import Fraction as F
from math import factorial
assert (F(54,1000)**40)*10**200>factorial(40)*10**30
assert 35**40*10**120>factorial(40)*10**90
assert 10**120>factorial(70)
assert F(45,100)*F(19,100)*600*F(124,100)> F(15,10)*41*F(100001,100000)
assert F(45,100)*2*198*F(99,100)>4*41
assert F(799,1000)*F(985,1000)>F(100001,100000)*2*F(36,100)
assert F(49,100)*F(9672,10000)>F(47,100)
assert F(822,1000)**2/300000 < F(2,1000)**2
assert (F(36,100)*F(19,100)/F(895,1000))**2*300000>41**2
print("linear-Q and shrinking-gap constants: PASS")
counts=[0,0,0,0]
for a in [10**10,10**12,10**30,10**36]:
  for Q0 in [F(2),F(9,4),F(100),F(a//1000000),F(a//300000)]:
    if not 2<=Q0<=F(a,300000): continue
    for xi in [F(1,120),F(7,20),F(4,5)]:
      b=int(xi*a*a/Q0)
      N=a*b; L=a+b-2; E=int(Q0*L); Q=F(E,L); D=Q-1; B=b-1; A=a-1; r=N-E; d=E-L
      c=((r-1)*L)//(E+1)+1
      r=(N*c+L+c-1)//(L+c)
      E=N-r; Q=F(E,L); D=Q-1; d=E-L
      if not 2<=Q<=F(a,300000) or not a*a<=120*Q*b or 5*Q*b>4*a*a: continue
      C=F(c,c-L); v=F(E,B); e=int(a/v); t=int(e*v)
      assert b>=2500*a and C<F(100001,100000)
      assert r-1>F(99,100)*A*B and F(d,A*B)<F(4,1000000)
      assert F(A,3)*A*B+F(A,3)*(r-1)<F(99,100)*A*(r-1)
      assert a*r>F(124,100)*Q*L*L
      if E<c:
        H_over_m=1+C*D
        counts[0]+=1
      else:
        H_over_m=C*Q
        assert Q**2>a/2
        counts[1]+=1
      n_over_m=1-F(e,t)*H_over_m
      assert n_over_m>F(19,100)*a/L
      assert min(A//3,B//(2*A),c-L)>600
      if a>=10**30:
        zeta=1-Q*b/a**2
        if zeta*zeta>=40000*Q/a:
           assert (n_over_m*L/a)**2>198**2*Q/a
           counts[2]+=1
for s in [10**8,10**9,10**15,10**20]:
    a=4*s**4; b=16*s**6-2000*s**5; L=a+b-2; c=4*s**2*L
    N=a*b; E=N//(4*s**2+1); r=N-E; Q=F(E,L); X=F(b,a); t=s*s-1
    zeta=1-Q*b/a**2
    assert 4<=a<=b<c<(a-1)*(b-1)
    assert a>=10**30 and 2<=Q<=F(a,300000)
    assert a*a<=120*Q*b and zeta>0 and zeta*zeta>=40000*Q/a
    assert t*L<E<(t+1)*(L-t)
    assert X*zeta*zeta<10**12 and a<X*X
    counts[3]+=1
print("controls by deficient-support regime, full-support possible regime, variable-gap, unbounded-family arithmetic:",counts)
print("PASS: no rank computation")
