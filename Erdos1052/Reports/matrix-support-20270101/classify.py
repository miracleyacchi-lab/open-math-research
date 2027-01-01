from math import prod,gcd
from functools import lru_cache
# Trial division, exact even for the last large number.
@lru_cache(None)
def factorint(x):
    ans={}
    p=2
    while p*p<=x:
        if x%p==0:
            ans[p]=0
            while x%p==0:
                ans[p]+=1
                x//=p
        p=3 if p==2 else p+2
    if x>1:ans[x]=1
    return ans
def isprime(x):return factorint(x)=={x:1}
from collections import Counter
b=20
Z=1<<b
sinks=[2**j-1 for j in range(2,b+1) if isprime(2**j-1)]
W=len(sinks)+5
@lru_cache(None)
def pp(x):
    # Odd prime power, excluding sinks.
    if x+1==((x+1)&-(x+1)):return False
    return len(factorint(x))==1

def val(n,p):
    k=0
    while n%p==0:
        k+=1
        n//=p
    return k
@lru_cache(None)
def idx(p):
    v=val(p-1,2)
    x=pow(2,(p-1)>>v,p)
    s=0
    while x!=1:
        x=x*x%p
        s+=1
    return s-1
def possible(ts,t,y):
    I=None
    rows=prod(r+1 for r in ts+[t,y])
    for v in ts+[t,y]:
        p,e=next(iter(factorint(v).items()))
        d=e-val(rows,p)
        if d<0:return False
        if d>0 and v not in sinks:
            s=idx(p)
            if s<0 or (I!=None and s!=I):return False
            I=s
    return True

small=set()
def record(a,ts):
    n=2**a*prod(ts)
    assert prod(t+1 for t in ts)*(2**a+1)==2*n
    small.add(n)

def lower(ts,P,Q):
    # For a < 20 all sinks and normal rows are visible.
    start=sum(val(r+1,2) for r in ts)-1
    for a in range(max(1,start),20):
        A=P*(2**a+1)
        B=Q*2**a
        d=2*B-A
        if d<0:continue
        if d==0:
            record(a,ts)
            continue
        if a<=start:continue
        if A%d==0:
            t=A//d
            if t>=3 and t%2 and gcd(t,Q)==1 and pp(t):record(a,ts+[t])
        if a<=start+1:continue
        for t in range(max(3,(A//d+1)|1),3*A//d+1,2):
            rem=d*t-A
            if A*(t+1)%rem:continue
            y=A*(t+1)//rem
            if y<=t or not y%2:continue
            if gcd(t,Q)==gcd(y,Q*t)==1 and pp(t) and pp(y):record(a,ts+[t,y])

counts=Counter()
def walk(P,Q,remaining,ts):
    if P>=2*Q:return
    if not remaining:
        # Remaining here means unprocessed sink labels, not all odd blocks.
        counts['states']+=1
        lower(ts,P,Q)
        d=2*Q-P
        if Z*d<=W*P:
            counts['near0']+=1
            return
        max1=3*P*(Z+W)//(Z*d-W*P)
        for t in range(max(3,(P//d+1)|1),max1+1,2):
            if gcd(t,Q)!=1 or not pp(t):continue
            counts['first']+=1
            A=P*(t+1)
            B=Q*t
            D=2*B-A
            if Z*D<=W*A:
                counts['near1']+=1
                if counts['near1']<4:print("near1",ts,t)
                continue
            lo=max(t+1,A//D+1)
            hi=A*(Z+W)//(Z*D-W*A)
            if hi<lo:continue
            counts['try']+=hi-lo+1
            for y in range(lo|1,hi+1,2):
                if gcd(y,B)!=1 or not pp(y):continue
                if not possible(ts,t,y):continue
                counts['candidate']+=1
                print("candidate",ts,t,y,flush=True)
                assert ts==[3,7,127,8191,5,13] and (t,y)==(157,841)
                assert val((t+1)*(y+1),79)==1 and idx(79)<0 and 79 not in ts
                counts['excluded79']+=1
        return
    r,*rest=remaining
    walk(P,Q,rest,ts)
    for mask in range(1<<len(rest)):
        subset=[r]+[s for i,s in enumerate(rest) if mask>>i&1]
        rem=[s for s in rest if s not in subset]
        t=2*prod(subset)-1
        while t<Z:
            if gcd(t,Q)==1 and pp(t):
                walk(P*(t+1),Q*t,rem,ts+[t])
            t=2*t+1

for mask in range(1<<len(sinks)):
    chosen=[s for i,s in enumerate(sinks) if mask>>i&1]
    walk(prod(s+1 for s in chosen),prod(chosen),chosen,chosen)
print(counts)
print(sorted(small))
assert counts['near0']==counts['near1']==0
assert counts['candidate']==counts['excluded79']==1
assert sorted(small)==[6,60,90,87360]
