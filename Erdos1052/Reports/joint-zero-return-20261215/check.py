from fractions import Fraction as F
from math import prod
# E-1 < (1/4) B^-3/2 for X>=6 via monotone ratio
assert 25**6 > 576*8**6
# square the Matveev constant, 1.4*30^6*3^4.5*2 < 10^12
assert 14**2*30**12*3**9*4 < 100*10**24
assert F(939,640)<F(3,2)
assert F(299,640)<F(1,2)
# On synthetic rational positive corrections, E-1=g/8, not actual UPN states.
count=0
for r in range(1,9):
    for d in range(2,150):
        ts=[F(1,d*(j+3)*2**(j+2)) for j in range(r)]
        P=prod(1+t for t in ts)
        if P>F(939,640): continue
        g=P-1
        E=1+g/8
        Fout=P/E
        assert Fout-1>g/2
        assert Fout-1<g
        assert g<=P*sum(ts)
        # synthetic normalized colors u_+ u_-=1 and u_-P_->1
        uplus=1+ts[0]/2
        assert (1/uplus)*P>1
        assert uplus-1<2*sum(ts)
        count+=1
# Geometric path telescoping (exact).
for p in range(7,100):
    for ell in range(1,20):
        b=[2**j*(p-1)+1 for j in range(ell)]
        assert prod(F(q+1,q) for q in b)==F(p+1,p-1)/F(b[-1]+1,b[-1]-1)*F(b[-1]+1,b[-1])
        assert prod(F(q+1,q) for q in b)<F(p+1,p-1)
print("PASS exact source and Matveev constants")
print("PASS",count,"synthetic correction and parity-repair inequality controls")
print("PASS geometric path telescoping")
print("LIMIT synthetic controls only; no actual UPN or unconditional X bound")
