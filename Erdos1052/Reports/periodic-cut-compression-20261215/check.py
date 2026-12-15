from fractions import Fraction as F
from itertools import product, combinations
from math import prod, gcd, isqrt

def prime(n): return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
def val(n,p):
    c=0
    while n%p==0: n//=p; c+=1
    return c

def factors(n):
    d={}; p=2
    while p*p<=n:
        if n%p==0:
            d[p]=val(n,p); n//=p**d[p]
        p+=1
    if n>1:d[n]=1
    return d

def height(x): return max(x.numerator,x.denominator)
counts=[0,0,0]
for d in range(1,4):
    for w in product((2,4,6,10), repeat=d):
        M=prod(w); C=sum(prod(w[i+1:]) for i in range(d)); beta=F(C,M-1)
        assert 0<beta<=1
        for t in (3,7,11,19,31):
            ps=[t]
            for n in range(1,3*d+3):
                ps.append(w[(n-1)%d]*ps[-1]-1)
                k,j=divmod(n,d)
                if not k:continue
                v,u=ps[d],ps[k*d]
                a,b=F(v+1)/(v-beta),(u-beta)/u
                assert prod((F(p+1,p) for p in ps[d:k*d+1]),start=F(1))==a*b
                for g,x in [(a,v),(b,u)]:
                    assert F(1,2)<=g<=3 and abs(g-1)<=F(4,x) and height(g)<=(x+1)**(d+1)
                counts[0]+=1
        for v in (3,7,11,19,31,43):
            if gcd(M,v)!=1:continue
            z=0
            for i in range(1,v+1):
                z=(M*z-C)%v
                if z==0:break
            assert z==0
            counts[1]+=1
for n in (6,60,90,87360,146361946186458562560000):
    f=factors(n); S={q for q in f if q==2 or f[q]>1}; P=set(f)-S
    owners={}; rows={}
    for q in S:
        stack=[p for p in factors(q**f[q]+1) if p in P]; owned=[]
        while stack:
            p=stack.pop(); assert p not in owners; owners[p]=q; owned.append(p)
            stack.extend(r for r in factors(p+1) if r in P)
        rows[q]=({r:val(q**f[q]+1,r)+sum(val(p+1,r) for p in owned) for r in S},F(q**f[q]+1,q**f[q])*prod((F(p+1,p) for p in owned),start=F(1)))
    assert set(owners)==P
    for k in range(1,len(S)+1):
        for I in combinations(S,k):
            ratio=F(2 if 2 in I else 1)
            for r in S:
                exp=sum(rows[q][0][r] for q in I) if r not in I else -sum(rows[q][0][r] for q in S if q not in I)
                ratio*=F(r)**exp
            assert ratio==prod((rows[q][1] for q in I),start=F(1))
            if k<len(S): assert 1<ratio<2
            counts[2]+=1
print('compression,height',counts[0], 'affine return',counts[1], 'actual source cuts',counts[2]); print('PASS arithmetic regression only')
