from fractions import Fraction as Q
from math import gcd, isqrt, prod

def primes_to(n):
    s=bytearray(b'\1')*(n+1); s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]: s[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if s[p]]

def labels(k):
    ps=primes_to(100000); small=set(ps); B=1<<k; out=[]; w=0
    while 2*5**w<=B:
        h=1
        while (x:=2**h*5**w)<=B:
            if (h in small if w==0 else (h+w)%2==1 and gcd(h,w)==1):
                p=x-1
                if p>=3 and all(p%r for r in ps if r*r<=p): out.append(x)
            h+=1
        w+=1
    return out

def parity_tail(k):
    B=1<<k; w=0; S=Q(0)
    while 2*5**w<=B:
        x=2**(1+w%2)*5**w
        while x<=B:x*=4
        S+=Q(4,3*x);w+=1
    for j in [w,w+1]: S+=Q(25,18*2**(1+j%2)*5**j)
    return S

xs=labels(56); delta=Q(1,2**35)
for k,a0,expected in [(43,40,54),(44,37,56)]:
    B=1<<k; N=sum(x<=B for x in xs)
    T=sum((Q(1,x) for x in xs if x>B),Q(0))+parity_tail(56)
    assert N==expected and 8*B*T<23
    assert Q(4*N,B)+8*T+Q(2,5**41)+Q(2,2**a0)<delta
    assert 5**41>B
    H=k-2; W=18
    assert 2**(H+1)*5>=2*B and 2*5**(W+1)>=2*B
    print(f'cutoff k={k}, a0={a0}, candidates={N}, 8BT<23, H<={H}, W<={W}')
for p in range(3,10001):
    assert Q(p*p,(p-1)**3)<=Q(1,p)+Q(8,p*p)
assert Q(6,2**40)<delta/4
assert 2**48*delta>2*48**2+18*48+50+2**11
print('Euler factor and gap constants PASS')

# Independently inspect every actual source balance in the five known examples.
examples=[{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},{2:6,3:1,5:1,7:1,13:1},{2:18,5:4,**{p:1 for p in (3,7,11,13,19,37,79,109,157,313)}}]
count=0
for f in examples:
    n=prod(p**e for p,e in f.items()); assert prod(p**e+1 for p,e in f.items())==2*n
    R={p for p,e in f.items() if p>2 and e>=2}; P={p for p,e in f.items() if p>2 and e==1}
    ch={p:[q for q in P if (p+1)%q==0] for p in P}
    assert all(sum(q in ch[p] for p in P)<=1 for q in P)
    F=prod(Q(p**e+1,p**e) for p,e in f.items() if p>2)
    for M in range(2,101):
        dirty=set()
        for p in sorted(P):
            if any(q>M and (p+1)%q==0 for q in R) or any(q in dirty for q in ch[p]):dirty.add(p)
        A=P-dirty; selected={p:min(q for q in ch[p] if q in dirty) for p in dirty if any(q in dirty for q in ch[p])}
        up={q:p for p,q in selected.items()}; seen=set(); used=set(); mass=[Q(0),Q(0)]; leaf=Q(0)
        for p in sorted(dirty-set(selected)):
            i=int(not ch[p]); t=p; z=Q(0)
            while True:
                assert t not in seen;seen.add(t);z+=Q(1,t)
                if t not in up:break
                t=up[t]
            assert z<=Q(2,p-1);mass[i]+=z
            if i:leaf+=Q(1,p+1)
            else:
                q=min(ch[p]);assert q in A and q not in used;used.add(q)
                assert z<=Q(2,M*q)
        assert seen==dirty
        assert mass[0]<=Q(2,M)*sum((Q(1,q) for q in A),Q(0)) and mass[1]<=4*leaf
        keep=prod(Q(p+1,p) for p in A)*prod(Q(q**f[q]+1,q**f[q]) for q in R if q<=M)
        removed=mass[0]+mass[1]+sum((Q(1,q**f[q]) for q in R if q>M),Q(0))
        assert 0<=F-keep<=2*removed;count+=1
print(f'known example pruning checks {count}')
