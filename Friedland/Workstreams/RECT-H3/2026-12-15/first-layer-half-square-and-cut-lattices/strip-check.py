from fractions import Fraction as Q
e=Q(1,1000)
# Positive coefficient comparisons after substituting a=1/u.
assert 5-444*e-12240*e**2>0 # lower bound of 5-444u-12240u^2
assert 3-66*e-360*e**2>0 # bounds the two pure-arm factors by expansion
assert 2*(1+Q(1,300))**2+Q(500,498)<Q(302,100)
a=500
assert Q(93,100)*(Q(a-1,2)-Q(1,a))>Q(404,10)+Q(11*a,30)
assert 20*(Q(1,2)-Q(21,1000))>6*(Q(101,100)+Q(1,2))
assert Q(1003,1000)*Q(26,10)<Q(262,100)
assert Q(888,1000)/(Q(42,100)+Q(1,715))>2
assert Q(201,100)*Q(296,1000)*Q(672,1000)+Q(284,1000)**2/4<Q(43,100)
assert Q(99,100)*Q(4,1)>Q(101,100)*Q(16,10)
print('PASS: exact fractional endpoint checks; no finite-field tangent witness claimed')
