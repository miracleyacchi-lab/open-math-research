from fractions import Fraction as F
assert 281216*61**3 < 490000*38*60*59
T=F(41,4)*100/F(113,25)
assert 226<=T<227
assert F(101,100)*F(113,25)**3/F(41,4)**2*227**3 < 205*226*225
assert F(41,4)*100/52 > 19
print("Exact endpoint comparisons for the two quadratic aspect regimes: 4/4.")
