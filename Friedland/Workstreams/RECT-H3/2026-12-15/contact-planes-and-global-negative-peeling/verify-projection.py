from fractions import Fraction as F

def check():
    for B, k, D, A, U in [(9, 18, F(1,25), F(1,8), F(1,9)), (4,64,F(1,10),F(1,4),F(13,100))]:
        assert F(1,3*B-2) == D
        assert F(1,k)+1/(2*B-3-F(3,k)) < A
        assert D+F(1,k) < U-U*U/2
        assert F(1,2)-D > A
        h=1-F(1,B)
        upper=F(2,k)+(1+A)*(1+F(1,k))/(B*k)+(1+h*U)**2/(4*h)
        lower=F(B,1+2*B)
        assert upper < lower
        print('projection cutoff',B,k,'upper',upper,'lower',lower,'gap',lower-upper)
    a=437
    assert F(a*a,2)-128*(2*a-129)>0
    z=F(7,24)
    assert z*(2-z)<F(1,2)
    slack=(z*a-1)**2/8-2-(5*a-2*(z*a-1)-3)
    deriv=z*(z*a-1)/4-5+2*z
    assert slack>0 and deriv>0
    print('positive-band comparison at 437:',slack,'derivative',deriv)
    print('bounded outer box: k<=435 a<=436 b<=1739 c<=2172')
    print('No enumeration of this box; no claim on the nonbounded branch.')

if __name__ == '__main__':
    check()
