from fractions import Fraction as F
x=F(19,250)
Phi=lambda s,t:-1+(s*s+s+2)*t-(3*s+1)*t*t
assert Phi(3,x)==F(39,6250)
# For s>=3 the increments are (2s+2)x-3x^2>0.
assert 8*x-3*x*x>0
# The derivative on [0,1/(s+1)] is at least s^2+s+2-6>0.
assert 3*3+3+2-6>0
least_gamma=5/(1+x)-1
assert 1-1/least_gamma>F(29,40)
assert (2-4*x)*F(29,40)==F(1537,1250)
assert (1+x/F(29,40))*(1+x)<F(119,100)<F(1537,1250)
print("exact fixed-axis overlap: PASS")
