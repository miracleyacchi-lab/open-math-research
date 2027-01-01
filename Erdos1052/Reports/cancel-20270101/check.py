from fractions import Fraction
from math import prod,gcd
from sympy import factorint, isprime

for n in (6,60,90,87360,146361946186458562560000):
    f=factorint(n)
    rows={p:p**e for p,e in f.items()}
    assert prod(x+1 for x in rows.values())==2*n
    for p,e in f.items():
        assert sum(factorint(x+1).get(p,0) for x in rows.values())==e+int(p==2)
    X=sorted(rows.values())
    roots=[x for p,x in rows.items() if p==2 or f[p]>1]
    O=sorted(set(X)-set(roots),reverse=True)
    print(n)
    for tag,order in [('ascending',X),('roots',sorted(roots)+O)]:
        a,b,G,V,U=1,1,1,1,1
        trace=[]
        for i,x in enumerate(order):
            g=gcd(x,b)*gcd(x+1,a+b)
            c,d=(a*x-b)//g,b*(x+1)//g
            V*=x
            U*=x+1
            G*=g
            assert G==gcd(2*V,U) and (c,d)==(2*V//G-U//G,U//G)
            if tag=='roots' and x in O:
                s=x+1
                for p in O:
                    if s%p==0: s//=p
                assert b%x==0 and g==x*s and a==s*c+b//x and a>=2*c+1
            if c==1 and len(X)-i>2:
                assert all(y>d for y in order[i+1:])
            a,b=c,d
            trace.append((x,g,G,a,b))
        assert (G,a,b)==(2*n,0,1)
        print(tag,trace)
for q in [2,3,5,7,11,13]:
    for e in range(2,33):
        for j in range(1,e):
            p,r=divmod(q**e+1,q**j-1)
            if r or p==2 or not isprime(p): continue
            assert (q==3 and j==1 and e&(e-1)==0) or (q==2 and ((j==1 and e&(e-1)==0) or (j==2 and e%2 and isprime(e))))
            assert Fraction(q**e+1,q**e)*Fraction(p+1,p)==Fraction(q**(e-j)+1,q**(e-j))
            print('split',q,e-j,e,p)
