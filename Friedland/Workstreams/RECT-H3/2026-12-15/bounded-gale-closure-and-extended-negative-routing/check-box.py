from fractions import Fraction as F

u = F(7,40)
assert F(1,64)+1/(3-F(3,64)) < F(3,8)
assert u-u*u/2 > F(1,7)+F(1,64)
assert (1+F(11,8)*F(65,64)/3)/64 < F(3,128)
assert F(65,64)/3 < 18/(7*(7+F(3,8)))
for bound in [F(5,128)+(1+u)**2/4,
              F(5,128)+(1-F(5,42)+u)**2/(4*(F(2,3)+u/3))]:
    print("endpoint upper",bound,"<",F(3,7))
    assert bound < F(3,7)
assert 436+1739-2-257 < 2048
assert 180**2 < 32512
assert 512+50+F(32512,50) < 1213
assert 256+F(32512,50) < 907
print("sharpened bounded outer box: k<=435 a<=436 b<=911 c<=1213")
