"""Rational verification of the constants in WIDER_CONTACT_BAND.md, not a rank test."""
from fractions import Fraction as F
a=1000
def f(s): return F(str(s))
L0,L1,B,R,H=map(f,(1.998,2.2,1.2,.978,1.024))
assert F(100,1)/(100+L1)>R
assert (1+f(1.022)/(L0*a))/R<H
assert R-F(1,a)>=f(.977) and f(.977)-f(.81)/a>f(.976)
assert (1-f(.84))**2>1-f(.977)
assert 2*f(.84)*f(.976)>f(1.62)
m=f(.276)
assert (f(.2)/m)**2+f(.048)/m<(1-f(.163))**2
assert (f(.163)*m)**6*a**4>720*B
assert f(.163)/7>L1/(100-L1)
assert H*m/L0<f(.142)
assert B/(100-L1)+f(.8)+F(1,a)<f(.814)
assert f(.142)*B*L1/(100*f(.009))+(f(.8)/f(.009)+1)/a<f(.51)
assert f(.8)*f(.358)>f(.283)>H*m
assert 2*H*m<f(.566)
assert f(1.022)/(L0*a)<f(.002)
assert f(2.319)**4>24*B and f(.064)**2*a>4
assert (f(2.383)*L1*2*H)**2 < (f(.35)*R)**2*a
assert (F(8,2)-1)**2>8*f(1.002)
assert f(.516)-f(.284)*B-f(1.032)/a>0
assert 2*H*7<15
assert 14*(1+L1/f(.685))<59
assert 61/(L0*a)+L1/(R*a)<f(.04)
assert 427<f(.96)*L0*a
N=50*50;r=2091;L=98;E=N-r;d=E-L
q=2;old=r-q;k=next(j for j in range(1,51) if j*(100-j)>old)
assert 2*k*old>N and d>L-1 and E-261>2*(d-239)+2
print("Wider band constants and selected-block example: rational checks passed.")
