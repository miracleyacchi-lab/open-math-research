"""Exact rational checks of TORUS_HIGH.md table (4). No rank experiment."""
from fractions import Fraction as F
from math import factorial
def check():
    a=130
    e=F('0.008')
    assert F(1,a)<e and F(1,a**3)<F('0.000001') and F(1,a**2)<F('.0001')
    assert 1-F(3,7)*(1+F(1,a))>F('.568')
    assert F(11,4)*F(3,7)-1 < 1
    entries=[
        ('.25','.30','6.3','.307','6','1.59','72','79','6.28','1.489','1.455'),
        ('.30','.35','4.8','.360','6','1.68','70','245','4.73','1.601','1.576'),
        ('.35','.40','3.9','.417','5','1.85','50','85','3.82','1.779','1.730'),
        ('.40','3/7','3.3','.452','5','1.95','52','169','3.21','1.889','1.840'),
    ]
    prev=F(1,4)
    for row in entries:
        l,h,M,U,n,d,R,B,M0,dmin,umax=map(F,row)
        assert l==prev and h>l
        prev=h
        assert int(n)==n and n>=3
        n=int(n)
        denom=F(3,4)*l-(F(5,2)+F(5,3)*(1/l-2))/a
        assert denom>0
        assert 1+F(2,a)+(1-l+max(0,F('2.75')*h-1)/a)/denom<M0<M
        x=(1+e)*h+F('.000001')
        assert x<F(1,2)
        assert h+min(F('3.024'),x/(1-2*x))/a<U
        G=1-(1+e)*h-F('.0001')
        assert d**n*(1-U+e)*M<R<B<((l-e)*a)**n/(factorial(n)*a*a)
        assert G-R/a>F('.10')
        assert G>F('.56') and M*U<2 and (1+e)*h+e<F('.441')
        assert d**n>2
        left=d*(1-M*U/((l-e)*a)-1/(F('.56')*a*a)-(1+F('.441')*2)/(F('.10')*a*a))
        right=(1+e)/(1-U)
        assert left>dmin>umax>right
        print('PASS',l,h,'strict gap exceeds',dmin-umax)
    assert prev==F(3,7)
    print('PASS: four rational rows, no sampled formats')
if __name__=='__main__':
    check()
