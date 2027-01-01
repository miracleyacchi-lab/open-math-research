"""Standard-library certificate for rational rank <=2. Run without -O."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd,prod
from itertools import count
assert __debug__
@lru_cache(None)
def fac(n):
    out={}
    p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1
            n//=p
        p=3 if p==2 else p+2
    if n>1: out[n]=1
    return out
def supp(t):return frozenset(fac(t+1))-{2}
def H(S):return sum(((p+1)&(-p-1)).bit_length()-1 for p in S)
def tail(T,primes):
    m=[2]
    for p in [2]+primes:
        m=[w*p**i for w in m for i in range(T.bit_length()+1) if w*p**i<=T]
    return F(len(m),T)+(1+F(1,T))*(prod(F(p,p-1) for p in primes)-sum(F(1,w) for w in m))
def ratio(ts):return prod(F(t+1,t) for t in ts)
T=[t for t in range(3,4097,2) if len(fac(t))==1]
sinks=[t for t in T if not supp(t)]
print("tails",float(tail(256,[3,5])),float(tail(4096,[3,5])))
assert ratio([t for t in sinks if t<=256])<F(8,5)
# log(8/5) < .471, certified by exp(.471)>8/5
def expgt(y,x):
    v=s=F(1)
    for i in range(1,12):
        v=v*y/i
        s+=v
    return s>x
assert expgt(F(471,1000),F(8,5))
# use threshold 512 for first row
assert F(471,1000)+tail(512,[3,5])+F(1,1024)<F(693,1000)
assert sum(F(2,(2*j+1)*3**(2*j+1)) for j in range(6))>F(693,1000)
def upper_one(R):
    allowed=[]
    for t in T:
        z=t+1
        while z%2==0:z//=2
        while z%R==0:z//=R
        if z==1:allowed.append(t)
    # If R=3 and 3 itself occurs then at most one further
    # non-sink row exists, with value at least 5.
    if R==3:
        return max(ratio([t for t in allowed if t!=3]),ratio(sinks)*F(6,5))
    if 3 in allowed and 9 in allowed:allowed.remove(9)
    return ratio(allowed)
for R in range(3,4097,2):
    assert expgt(F(652,1000),upper_one(R)),R
assert F(652,1000)+tail(4096,[3,5])+F(1,1024)<F(693,1000)
rows=[(x,next(iter(fac(x))),supp(x)) for x in T if supp(x)]
pairs=[(p,q,s,u) for x,p,s in rows if x<=512 for y,q,u in rows if p!=q]
Hmax=max(H(s|u) for p,q,s,u in pairs)
print("pairs,Hmax",len(pairs),Hmax)
for a in count(10):
    # omega(Y) <= floor((a+1+3)/3) via product >= 3*5*7*8**(omega-3)
    if a>=3*Hmax+6:
        print("analytic cutoff",a)
        break
    # crude estimate avoids factoring large Y
    if Hmax+2*((a+4)//3)<a+1:continue
    Y=frozenset(fac(2**a+1))
    if Hmax+H(Y)<a+1: continue
    for p,q,s,u in pairs:
        if p in Y|u and q in Y|s:
            assert H(Y|s|u)<a+1,(a,p,q,s,u)
def extend(n,A,B,last):
    if A==B:
        yield n
        return
    if A>B:return
    h=((B&-B).bit_length()-1)-((A&-A).bit_length()-1)
    if h<=0:return
    t=max(last+1,(B-1)//(B-A))|1
    while A*(t+1)**h>=B*t**h:
        if gcd(n,t)==1 and len(fac(t))==1:
            yield from extend(n*t,A*(t+1),B*t,t)
        t+=2
small=sorted(n for a in range(1,10) for n in extend(2**a,2**a+1,2**(a+1),1))
print("small",small)
assert small==[6,60,90,87360]
