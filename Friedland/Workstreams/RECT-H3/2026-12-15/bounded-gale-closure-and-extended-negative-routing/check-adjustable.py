"""Rational inequality checks for adjustable aspect ratios, plus gate examples.
Not a tensor-rank or Lean verification.
"""
from fractions import Fraction as F
z=10
X=F('1.1')
assert F('1.021')/1998 < F('.00052')
assert (1+F('.00052'))/F('.98') < F('1.022')
assert F('1.022')/F('.998') < F('1.025')
assert F('.37')*F('.12') > F('.04')
assert 4**z > 10**4*z*z and 4*z*z>(z+1)**2
assert F(2*(z+1),6*(z+1)-2)<F('.37')
assert F('1.2')*2*F('2.044')/F('.979') < F('5.02')
assert 4**5 > 1000 and F('5.02')*4/100 < F('.21')
assert 1/F('.37') < F('2.71') and F('2.044')*F('2.71') < F('5.54')
assert 2*F('.0554')<F('.979')
assert F('1.002')*F('.0271') < X-1
assert F('.027') + F(2,979) < F('.03')
assert F('.27')*F('2.71') < F('.97')
assert (F('.3')*z+1)**2 > F('1.002')*F('1.3')*z
assert 2*F('.3')*(F('.3')*z+1)>F('1.002')*F('1.3')
assert F('5.54')/F('.7')<10
assert F('2.044')*F('1.3')<F('2.66')
assert F('.7')-F('.001')-F('.0266')>F('.672')
assert F('2.66')*(1+(1+X)/F('.672'))<10*X*X
print("adjustable aspect endpoint inequalities passed")

a,X,z=10**7,1000,15
b=a*X
N,L=a*b,a+b-2
assert a**(z-2) >= (100*z)**(z-2)*X**(z+1)
assert a<1000*X*X
for c in (100*X*X*a, N*L//(L+a//100)-L, N*L//(L+2*10**8)-L):
    assert max(100,6*(z+1))*X*X*a<=c<(a-1)*(b-1)
    E=N*L//(L+c)
    d=E-L
    assert E<2*X*L
    assert d*4*z<=a or d>=10*z*X*X
    print("example gate only:",a,b,c,"d =",d,"E >= 2L:",E>=2*L)
