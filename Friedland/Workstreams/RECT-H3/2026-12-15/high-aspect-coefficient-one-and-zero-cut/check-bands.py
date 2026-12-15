"""Exact finite arithmetic controls; no rank computation."""
from fractions import Fraction as F
from math import factorial, isqrt
def ceildiv(a,b): return -(-a//b)
assert F(49,1000)**40 * 10**160 > factorial(40)*10**24
# At a=10^10, a^(1/3)>2100; use this jointly with a^3.
assert F(21,100)**40*10**(400//3) > 10**30*factorial(40)
assert F(45,100)*F(19,100)*600*F(124,100)>F(15,10)*41*F(100001,100000)
assert F(45,100)*F(94,100)*200*F(11,10)>F(22,10)*41*F(1003,1000)
assert F(201,100)*F(208,1000)*F(949,1000)+F(206,1000)**2/4<F(41,100)
print("frame and sequential constants: PASS")
counter=0
for higher in [False,True]:
  for a in ([10**10,10**10+1,10**12,10**18] if higher else [10**8,10**8+1,10**10,10**14]):
    qmax=1
    while (100*(qmax+1))**3<=a and qmax<10000:
        qmax+=1
    samples=([F(2),F(7,3),F(10),F(qmax)] if higher else
             [F(10000001,10000000),F(101,100),F(102,100),F(11,10),F(14,10)])
    for Q in samples:
      if higher and Q**3*100**3>a: continue
      lo=a*a/(120*Q) if higher else F(a*a,120)
      hi=F(4,5)*a*a/Q if higher else F(9,10)*a*a
      for b in (ceildiv(lo.numerator,lo.denominator),int(hi)):
        N=a*b; L=a+b-2; B=b-1; A=a-1
        E=int(Q*L)
        if higher and E<2*L: continue
        if not higher and (E-L)<200: continue
        d=E-L; D=F(d,L); Q0=F(E,L)
        r=N-E; v=F(E,B)
        cmin=((r-1)*L)//(E+1)+1
        cmax=r*L//E
        assert cmin<=cmax
        c=cmin
        assert c>E and c>L
        sigma=r*L-c*E
        C=F(c,c-L)
        e0=int(a/v); e=e0
        if higher:
            cn=F(19,100)
            assert C<F(100001,100000)
            assert r-1>F(99,100)*A*B
            assert F(A,3)*A*B+F(A,3)*(r-1)<F(99,100)*A*(r-1)
            assert a*r*25>31*Q0*L*L
            assert (13*Q0*a)**2/(N*4) < F(1,2) # loose checked control
        elif D<F(1,50):
            cn=F(94,100)
            assert a*r*10>11*L*L
            delta=v-1
            assert e0*delta>1
            val=F(int(e0*delta),1)/delta
            e=ceildiv(val.numerator,val.denominator)
            assert e0<=2*e<=2*e0
        else:
            cn=F(18,100)
            delta=v-1
            frac=e0*delta-int(e0*delta)
            if frac>F(1,2):
                val=(frac-F(1,2))/delta
                e-=ceildiv(val.numerator,val.denominator)
            assert 0<=e0-e<=25
        t=int(e*v)
        assert e<=t<=a and t*B<=e*E
        assert 1-F(e,t)*(1+C*D) > cn*a/L
        counter+=1
print("admissible band endpoint controls:",counter)
print("PASS: arithmetic only")
