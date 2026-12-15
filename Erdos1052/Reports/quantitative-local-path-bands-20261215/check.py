from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, isqrt

# Independent small exact checks of the finite-state ingredients, not evaluation
# of the enormous universal bound and not enumeration of unknown UPNs.
def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]
def val(a,p):
    v=0
    while a%p==0: a//=p;v+=1
    return v
def supported(a,S):
    for p in S:
        while a%p==0:a//=p
    return a==1
Slist=[s for k in range(5) for s in combinations((2,3,5,7),k)]
state=exit_checks=affine=identity=0
for V in range(1,41):
    for S in Slist:
        D=1
        for q in S:D*=q**val(V,q)
        v=V//D
        states=[x for x in range(1,v+1) if all(x%q for q in S)]
        indeg={x:[] for x in states}
        for x in states:
            for m in range(2,2*V+1,2):
                y=m*x-v
                if y in indeg and supported(m,S):indeg[y].append((x,m))
        assert all(len(a)<=1 for a in indeg.values())
        for y,edges in indeg.items():
            for x,m in edges:
                part=1
                for p in S:part*=p**val(y+v,p)
                assert part==m and (y+v)//m==x
            state+=1
    for z in range(1,V+1):
        for m in range(2,8*V+3,2):
            if m*z-V>V:
                assert Q(m*z-2*V,V*m)>=Q(1,4*V*V)
                exit_checks+=1
# Check affine return independent of prime-chain primality, for periodic words.
for p in primes(37):
    if p<=7:continue
    for word in product((2,4,6),repeat=3):
        def step(x):
            for m in word:x=(m*x-1)%p
            return x
        assert len({step(x) for x in range(p)})==p
        x=0
        for _ in range(p):
            x=step(x)
            if x==0:break
        assert x==0
        affine+=1
# Telescoping and bounded-prefix identities on actual prime path fragments.
P=set(primes(4000))
for p in sorted(P):
    if p==2 or p>41:continue
    def visit(q,A,F,tail,depth):
        global identity
        assert Q(q,A)==p-tail and F==Q((p+1)*A,q)
        assert A*(p-1)<=q
        identity+=1
        if depth==0:return
        for m in (2,4,6,8,10):
            z=m*q-1
            if z in P:visit(z,A*m,F*Q(z+1,z),tail+Q(1,A*m),depth-1)
    visit(p,1,Q(p+1,p),Q(0),5)
# Small direct checks of the dyadic coefficient identity and macro capacity.
count=0
for k in range(1,31):
    assert 4*comb(k+1,2)+16*(1+comb(k+2,1))+2==2*k*k+18*k+50
    for D in range(1,11):
        B=2**k
        assert B*(D*B)<D*B*B+1
        count+=1
print(f'states={state} crossings={exit_checks} affine={affine} prime_path_fragments={identity} dyadic_macro={count} PASS')
