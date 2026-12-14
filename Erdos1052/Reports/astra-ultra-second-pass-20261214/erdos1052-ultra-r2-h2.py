"""Finite carry/ordering identities only; does not verify the Subspace Theorem or little-o."""
from math import prod
from collections import Counter
from random import Random

def val(x,p):
    y=0
    while x%p==0:
        y+=1; x//=p
    return y

def factors(n):
    out=[]
    d=3
    while d*d<=n:
        while n%d==0:
            out.append(d); n//=d
        d+=2
    if n>1: out.append(n)
    return out

def replay(e,mode,rng,count):
    roots=factors((5**e+1)//2)
    h=w=0; carry=1; history=[]
    while roots:
        roots.sort()
        p=roots.pop([0,-1,rng.randrange(len(roots))][mode])
        D=prod(roots)
        assert carry==2**(1+h)*D*p-5**(e-w)
        assert carry>0 and carry%2==1 and D%5 and D%2
        history.append((carry,h,w,D))
        u=val(p+1,2); v=val(p+1,5)
        R=(p+1)//(2**u*5**v)
        roots.extend(factors(R))
        numerator=carry+2**(1+h)*D
        assert numerator%5**v==0
        carry=numerator//5**v
        h+=u; w+=v
        assert w<=e
    assert carry==2**(1+h)-5**(e-w)
    history.append((carry,h,w,1))
    for i,(s,H,W,_) in enumerate(history[:-1]):
        z=s
        for j in range(i,min(i+12,len(history)-1)):
            _,a,b,d=history[j]
            z+=2**(1+a)*d*5**(b-W)
            assert z==history[j+1][0]*5**(history[j+1][2]-W)
            count['windows']+=1
    count['runs']+=1
    count['rows']+=len(history)-1
    return h,w,carry

rng=Random(1052)
count=Counter()
# Partial five-source forests; not assumed completable or squarefree.
for e in range(1,25):
    assert len({replay(e,m,rng,count) for m in (0,1,2,2)})==1
# Known solutions with a factor 5: exponents 1 and 4.
for n,e in [(60,1),(87360,1),(146361946186458562560000,4)]:
    assert val(n,5)==e
    h,w,carry=replay(e,0,rng,count)
    assert 2**h<5**(e-w)<2**(h+1)
print(dict(count))
