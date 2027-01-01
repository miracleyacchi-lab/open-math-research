from fractions import Fraction
from math import prod,gcd
from sympy import factorint, isprime

for n in (6,60,90,87360,146361946186458562560000):
    f=factorint(n)
    rows={p:p**e for p,e in f.items()}
    assert prod(x+1 for x in rows.values())==2*n
    for p,e in f.items():
        assert sum(factorint(x+1).get(p,0) for x in rows.values())==e+int(p==2)
    O=sorted(p for p in f if p%2 and f[p]==1)
    if len(O)<2: continue
    color={p:0 for p in f if p not in O}
    for p in reversed(O):
        q,=[q for q,x in rows.items() if (x+1)%p==0]
        color[p]=1-color[q]
    for h in range(1,min(8,len(O)-1)+1):
        small=set(O[:h+1])
        side=max((0,1),key=lambda c:prod(p for p in O if p not in small and color[p]==c))
        core=[x for p,x in rows.items() if p not in small and color[p]==side]+[O[0]]
        B=prod(p+1 for p in O[1:h+1])
        L=prod(p for p in O if p not in small and color[p]==side)
        A=[]
        for mask in range(2**h):
            T=core+[p for j,p in enumerate(O[1:h+1]) if mask>>j&1]
            R=prod(Fraction(x+1,x) for x in T)
            assert R.denominator%L==0
            a=(R-1).numerator
            assert all(a%p for p in O if p not in small)
            assert all(gcd(a,b)<=B for b in A)
            A.append(a)
        from math import lcm
        ext=[]
        for i,a in enumerate(A):
            e=a//gcd(a,lcm(*(A[:i]+A[i+1:])))
            while gcd(e,n)>1: e//=gcd(e,n)
            if e>1: ext.append((i,e))
        assert all(gcd(a,b)==1 for i,a in ext for j,b in ext if i!=j)
        print(n,h,len(A),len(ext),ext[:4])
