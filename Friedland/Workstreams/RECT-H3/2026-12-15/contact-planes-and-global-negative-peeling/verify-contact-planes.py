"""Exact constant checks for CONTACT_PLANES.md, not a rank computation."""
from fractions import Fraction as F

def run():
    n = 0
    def check(cond):
        nonlocal n
        n += 1
        if not cond:
            raise AssertionError(f"constant check {n}")
    a = 1000
    L0, L1, B = F('1.998'), F('2.1'), F('1.1')
    R = F('.979')
    H = F('1.023')
    check(2 - F(2, a) >= L0)
    check(100/(100 + L1) > R)
    check((1 + F('1.021')/(a*L0))/R < H)
    check(R - F(1,a) >= F('.978'))
    check(F('.978') - F('.75')/a > F('.977'))
    check((1-F('.84'))**2 > 1-F('.978'))
    check(2*F('.84')*F('.977') > F('1.5'))
    M = F('.17')
    check((F('.1')/M)**2 + F('.044')/M < (1-F('.22'))**2)
    check((F('.22')*M)**6*a**4 > 720*B)
    check(F('.22')/7 > L1/(100-L1))
    check(M*H/L0 < F('.088'))
    check(B/(100-L1)+F('.5')+F(1,a) < F('.5123') < 1-M)
    check(F('.5')*F('.412') > F('.174') > H*M)
    check(2*H*M < F('.348'))
    check(F('1.021')/(a*L0) < F('.002'))
    check(F('2.27')**4 > 24*B and F('.07')**2*a > 4)
    check((F('2.34')*L1*2*H)**2 < (F('.33')*R)**2*a)
    check(6*F('.5')**2 > F('1.002'))
    check(F('.348')+F('.63')+F(1,a)<1)
    check(F('.63')*F('.652') > F('.348')*B)
    check(2*H*5 < 11)
    check(10*(1+L1/F('.689')) < 41)
    check(43/(L0*a)+L1/(a*R)<F('.04'))
    check(215 < F('.96')*a*L0)
    check(R*a > 5*L1+F(11,a))
    print(f"contact planes: {n} rational constant checks passed")
if __name__ == '__main__':
    run()
