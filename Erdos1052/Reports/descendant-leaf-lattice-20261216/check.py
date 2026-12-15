from math import isqrt
from fractions import Fraction
from random import Random

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def filters(M):
    return ([q for q in range(3,M+2) if q!=5 and M%(q-1)==0 and prime(q)],
            [q for q in range(2,M+1) if M%q==0 and prime(q)])

def sieve(M):
    qs,ps=filters(M); allmask=(1<<M)-1
    def periodic(m):
        assert M%m==0
        return allmask//((1<<m)-1)
    pm={q:periodic(q) for q in ps}
    parity=[periodic(2)<<1,periodic(2)]
    tab=[]
    for q in qs:
        r={}; v=pow(5,-1,q); x=1;j=0
        while x not in r:
            r[x]=j;j+=1;x=x*v%q
        assert x==1 and M%j==0
        tab.append((q,r,periodic(j)))
    x=[1]*len(tab); total=0
    for h in range(M):
        v=parity[h%2]
        for q in ps:
            if h%q==0:v&=~pm[q]
        for i,(q,r,rep) in enumerate(tab):
            z=r.get(x[i])
            if z is not None:v&=~(rep<<z)
            x[i]=x[i]*2%q
        total+=v.bit_count()
    return total,len(qs)

def brute(M):
    qs,ps=filters(M)
    return sum((h+w)%2==1 and all(h%q or w%q for q in ps)
        and all(pow(2,h,q)*pow(5,w,q)%q != 1 for q in qs)
        for h in range(M) for w in range(M))

for M in (6,12,60,360):
    assert sieve(M)[0]==brute(M)
print("small-modulus brute cross-checks passed")

for M,expected in [(2520,1680192),(5040,6210432),(10080,24818688),(65520,1001839104)]:
    v,q=sieve(M); assert v==expected
    print(f"m={M} residue count={v} prime filters={q} density={Fraction(v,M*M)} gamma={Fraction(9*v,2*M*M)}",flush=True)

rng=Random(20261216)
pairs=[(h,w) for h in range(1,35) for w in range(30) if (h+w)%2==1]
for _ in range(5000):
    a=rng.sample(pairs,rng.randrange(1,150)); L=len(a);H=sum(h for h,w in a);W=sum(w for h,w in a)
    assert 8*L**3<=9*H*(2*W+L)
    b=[(h,w) for h,w in a if w>0];p=len(b);hp=sum(h for h,w in b);wp=sum(w for h,w in b)
    z=[(h,w) for h,w in a if w==0]
    assert len(z)**2<=sum(h for h,w in z)
    assert 8*p**3<=9*hp*(2*wp-p)
print("5000 arbitrary leaf lattice controls passed")

controls=0
for C in range(2,65):
    for h in range(1,8):
        p=C*2**h-1
        for N in range(3,120,2):
            if pow(2,N,p)!=p-1:continue
            assert h<N
            assert 2**(h*h-h)<=C**(N-h)
            controls+=1
print(f"{controls} binary affine divisor controls passed")

for _ in range(20000):
    R=rng.randrange(1,100); U=rng.randrange(R,1000); B=rng.randrange(1,1000); a=U+B
    assert (U-R)**2-(R*a-U)*B==(a-R)**2-((R+1)*a-2*R)*B
print("20000 binary convex algebra controls passed")
assert Fraction(13,14)*(Fraction(9,16)-Fraction(1,44))>Fraction(1,2)
print("all exact regressions passed; not an absolute transfer bound")
