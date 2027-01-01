from fractions import Fraction
from math import prod,gcd
from sympy import factorint, isprime

for n in (6,60,90,87360,146361946186458562560000):
    f=factorint(n)
    rows={p:p**e for p,e in f.items()}
    assert prod(x+1 for x in rows.values())==2*n
    for p,e in f.items():
        assert sum(factorint(x+1).get(p,0) for x in rows.values())==e+int(p==2)
    print(n)
    E=Fraction(2)
    for x in sorted(rows.values()):
        E*=Fraction(x,x+1)
        a=(E-1).numerator
        if a and gcd(a,n)!=a:
            print("cut",x,E-1,"outside n", {p:e for p,e in factorint(a).items() if n%p})
    X=[x for p,x in rows.items() if p==2 or f[p]>1]
    U=prod(x+1 for x in X)
    V=prod(X)
    D=U-V
    direct=[p for p in f if p%2 and f[p]==1 and U%p==0]
    assert gcd(D,prod(direct))==1
    print("terminal",X,D,factorint(D),direct)
assert isprime(8389)
