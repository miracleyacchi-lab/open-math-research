from math import prod,gcd
from sympy import factorint
for N in (6,60,90,87360,146361946186458562560000):
    a=factorint(N)[2]
    Z=2**a+1
    rows=[(p,p**e) for p,e in factorint(N).items() if p!=2]
    for mask in range(1<<len(rows)):
        C=prod(x for i,(p,x) in enumerate(rows) if mask>>i&1)
        S=prod(x+1 for i,(p,x) in enumerate(rows) if mask>>i&1)
        z=N//(2**a*C)
        g=gcd(2*C,S);A=2*C//g;B=S//g
        A0=A//(A&-A);B0=B//(B&-B)
        J=gcd(A0,Z);D=Z//J;U=A0//J
        O=prod((x+1)//((x+1)&(-x-1)) for p,x in rows if z%p==0)
        v,r=divmod(z,B0*D)
        assert not r and O==U*v
        outside=v
        for p in factorint(Z):
            while outside%p==0:outside//=p
        scale=(2 if a%2==0 else 4)**len(factorint(D))
        assert outside*A0*scale>=Z
        assert (outside*A0*1024)**2>=Z
        if not mask:print(N,a,Z,v,outside,scale,1<<len(rows))
