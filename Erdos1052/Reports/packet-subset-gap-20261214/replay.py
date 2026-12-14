from fractions import Fraction as Q
from itertools import product
from math import prod, factorial
p=[3,7,11,13,17,19,23]
core=gaps=scalar=vector=0
for a in product(range(3),repeat=len(p)):
    P=[q for q,j in zip(p,a) if j==1]; R=[q for q,j in zip(p,a) if j==2]
    A=prod((Q(q+1,q) for q in P),start=Q(1)); B=prod((Q(q+1,q) for q in R),start=Q(1))
    if A>=2 or B>=2: continue
    f=A/B; assert f.denominator<=2*factorial(23); core+=1
    for c,k in product(range(-2,3),range(-7,8)):
        g=Q(5)**c*Q(2)**k
        if not Q(1,4)<g<4: continue
        V=5**abs(c); D=8*V*V*factorial(23)
        assert g.denominator<=4*V*V
        if f==g: assert not P and not R and c==k==0
        else: assert abs(f-g)>=Q(1,D)
        gaps+=1
for n in range(1,5):
    for w in product(range(10),repeat=n):
        s=sorted(sum(x for x,b in zip(w,m) if b) for m in product([0,1],repeat=n))
        for C in range(3):
            if all(b-a>C for a,b in zip(s,s[1:])): assert sum(w)>=(C+1)*(2**n-1)
            scalar+=1
for n in range(1,4):
    for f in product(range(4),repeat=2*n):
        w=list(zip(f[::2],f[1::2])); s=[tuple(sum(w[i][j] for i in range(n) if m>>i&1) for j in range(2)) for m in range(2**n)]
        for C in range(2):
            if all(max(abs(a-b) for a,b in zip(x,y))>C for i,x in enumerate(s) for y in s[:i]):
                assert 2**n<=prod(1+sum(x[j] for x in w)//(C+1) for j in range(2))
            vector+=1
print(core,gaps,scalar,vector)
