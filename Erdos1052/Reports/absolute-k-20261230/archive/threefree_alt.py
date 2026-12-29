"""Alternative 3-free search. No floating-point comparisons."""
from fractions import Fraction
from math import prod, isqrt
from collections import defaultdict
from heapq import nsmallest
assert __debug__
if not __debug__: raise RuntimeError("Assertions required")
R=3000
B=320000
Q=10**15
limit=693147180559900
for a in range(2,50,2):
    assert prod(Fraction(6*i+2,6*i+1) for i in range(1,a+2))*(1+Fraction(1,2**a))<2
assert Fraction(limit,Q)+Fraction(1,2**50)<sum(Fraction(2,3**(2*i+1)*(2*i+1)) for i in range(19))
def upper(x):
    u=Fraction(1,x)
    y=Q*(u-u*u/2+u**3/3-u**4/4+u**5/5)
    return 1+y.numerator//y.denominator
def valuation(x,p):
    j=0
    while x%p==0:
        x//=p
        j+=1
    return j
# Trial division by small primes. For p = 2 mod 3 only even exponents are allowed.
ps=[]
options={}
weights={B:upper(B)}
for p in range(2,B+1):
    for d in ps:
        if d*d>p: break
        if p%d==0: break
    else: d=p
    if p%2==0 and p>2:continue
    if d*d<=p and p%d==0:continue
    ps.append(p)
    if p<5:continue
    x=p if p%3==1 else p**2
    ts=[]
    z=x
    while z<=B:
        ts.append(z)
        weights[z]=upper(z)
        z*=x
    if ts:options[p]=ts
    elif p<=139: options[p]=[]
small=[p for p in options if p<=139]
# Alternative ordering prioritizes the largest possible contributions.
small.sort(key=lambda p:options[p][0] if options[p] else B+1)
allterms=sorted((x,p) for p,v in options.items() for x in v)
visited=leaves=0
def explore(present,i,cost):
    global visited,leaves
    visited+=1
    cap={p:valuation(x,p)-sum(valuation(y+1,p) for y in present.values()) for p,x in present.items()}
    if any(rem<0 for rem in cap.values()):return 0
    done=set(small[:i])
    # Group by a chosen incident prime. Greedy maxima in each group.
    buckets=defaultdict(list)
    free=set()
    fixed=[]
    powers=[(q,q**(k+1)) for q,k in sorted(cap.items())]
    for x,p in allterms:
        if p in done or p in free:continue
        q0=None
        for q,mod in powers:
            if (x+1)%mod==0:break
            if q0 is None and (x+1)%q==0:q0=q
        else:
            if q0 is None:free.add(p);fixed.append(x)
            else:buckets[q0].append(x)
    for q,xs in buckets.items():fixed.extend(xs[:cap[q]])
    candidates=nsmallest(R-len(present),fixed+[B]*R)
    bound=cost+sum(weights[x] for x in candidates)
    if bound<limit:
        leaves+=1
        return bound
    q=small[i]
    ans=explore(present,i+1,cost+weights[B])
    for t in options[q]:
        ans=max(ans,explore({**present,q:t},i+1,cost+weights[t]))
    return ans
best=explore({},0,0)
assert 0<best<limit
lowest=sorted(ts[0] for ts in options.values() if ts)[:3001]
assert len(lowest)==3001 and prod(lowest)*2**3000>10**13752
print("B, R, Q, visited, leaves, upper bound in units of 1/Q",B,R,Q,visited,leaves,best)
print("PASS")
