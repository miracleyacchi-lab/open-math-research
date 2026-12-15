"""Rational checks for inverse-rate refinement; analysis of exp is in proof."""
from fractions import Fraction as Q
# n bound remains after discarding last possible event.
for x in (512,513,1024,2048):
    assert 1+40*x**3+40*x<=80*x**3
    assert 80*x**3<=2**x//4 and 12800*x**4<=2**x
# R<=5, t=R/12288<1; exact simulations of inverse potential
# with an interval product whose cumulative eps >= R_end/6144.
controls=0
for j in range(1,101):
    r0=Q(j,20)
    for k in range(1,21):
        loss=Q(k,1000)
        r=r0*(1-loss/2)
        if loss>=r/6144:
            assert 1/r-1/r0>=Q(1,24576)
            controls+=1
assert Q(5,12288)<1
assert 3*24576==73728
print('inverse-potential rational controls',controls)
print('PASS: explicit inverse-rate constants; no absolute X bound')
