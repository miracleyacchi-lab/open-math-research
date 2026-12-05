# Arithmetic replay of perfect local/global family (same 10000 parameter cases as local verify.py).
from itertools import product
n=0
for D,e,X,Y in product(range(2,22),range(2,22),range(5),range(5)):
    s=(D-1)*(e-1); x=s*X;y=s*Y
    h=s+x*(e-1)+y*(D-1);B=h+x;C=h+y
    a=s+h+x+y;p=s+B;q=s+C
    assert a*D*e==D*p+e*q+(a-2)*s
    assert p%s==q%s==0
    b=D*p//s;c=e*q//s;r=p*q//s
    assert a*b*c==r*(a+b+c-2)
    n+=1
print(f"PASS perfect_arithmetic={n}")
