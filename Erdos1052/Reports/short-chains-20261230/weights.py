"""Integer upper bounds on the constant terms of the linear estimates.
Run in Python 3 without -O. No external dependencies."""
from fractions import Fraction as F
from collections import Counter
from math import prod
import sys
if not __debug__:raise RuntimeError("enable assertions")
Q=10**14
B=1<<20
def up(x,y):return (x+y-1)//y
def score(t):return up(Q*(6*t*t-3*t+2),6*t**3)
def power_table():
    isp=bytearray([1])*(B+1)
    for p in range(2,B+1):
        if isp[p] and p*p<=B:isp[p*p::p]=bytes((B-p*p)//p+1)
    cand={}
    for p in range(5,B+1):
        if not isp[p]:continue
        e=1;t=p
        while t<=B:
            if t%3==1:cand[t]=(p,e)
            t*=p;e+=1
    return cand,[p for p in range(5,400) if isp[p]]
cand,small=power_table()
xs=sorted(cand)
def prepare(k):
    c=up(Q,k)
    assert c*(B-1)>=2*Q
    w={}
    table=[]
    for t in reversed(xs):
        g=up(2*Q,B-1)
        for x in range(2*t-1,B+1,6*t):
            if x in w:g=max(g,w[x])
        w[t]=score(t)+min(c,g)
        v=w[t]-(0 if t&(t+1)==0 else c)
        if v>0:table.append((t,*cand[t],v))
    return sorted(table,key=lambda z:-z[3])
def solve(table,goal,P):
    ps=[p for p in small if p<=P]
    ids={p:i for i,p in enumerate(ps)}
    options=[[] for p in ps]
    nodes=Counter();closed=Counter()
    # Precompute the divisors of t+1 in the order of branching.
    data=[]
    for t,p,e,w in table:
        ops=[]
        x=t+1
        for q in ps:
            if x%q:continue
            b=0
            while x%q==0:x//=q;b+=1
            ops.append((ids[q],b))
        i=ids.get(p,len(ps))
        data.append((i,p,w,ops))
        if p in ids:options[i].append((e,w,ops))
    # Decided bases are absent from the list of undetermined scores.
    # For a positive decision, remaining valuations cap the number of contributions.
    def go(i,cap,f):
        nodes[i]+=1
        rem=cap[:]
        used=set()
        val=f
        for j,p,w,ops in data:
            if j<i:continue
            hit=None
            for a,b in ops:
                if a>=i:break
                if cap[a]<0:continue
                if b>cap[a]:hit=-1;break
                if hit is None:hit=a
            if hit is None:
                if p in used:continue
                used.add(p)
            elif hit<0 or rem[hit]==0:continue
            else:rem[hit]-=1
            val+=w
            if val>=goal and i<len(ps):break
        if val<goal or i==len(ps):
            closed[i]+=1
            return val
        # Includes labels of zero score, labels beyond B, and absent primes.
        best=go(i+1,cap+[-1],f)
        for e,w,ops in options[i]:
            nxt=cap[:]
            for j,v in ops:
                if j>=i:break
                if nxt[j]>=0:
                    if nxt[j]<v:break
                    nxt[j]-=v
            # Check the full system again (a break at a later undecided index is harmless).
            if any(j<i and cap[j]>=0 and cap[j]<v for j,v in ops):continue
            best=max(best,go(i+1,nxt+[e],f+w))
        return best
    ans=go(0,[],0)
    return sum(nodes.values()),sum(closed.values()),max(nodes),ans
settings=[(200,4600,97),(500,4950,113),(1000,5200,113),(2500,5530,113),
          (5000,5800,113),(10000,6010,113),(15000,6140,113),(20000,6230,113),
          (25000,6310,113),(30000,6360,113),(40000,6450,113),
          (50000,6530,113),(60000,6600,113),(80000,6720,113),(100000,6820,113)]
def check():
    for a in range(2,50,2):
        assert (1+F(1,2**a))*prod(F(6*i+2,6*i+1) for i in range(1,a+2))<2
    assert F(69314718055990,Q)+F(1,2**50)<2*sum(F(1,(2*i+1)*3**(2*i+1)) for i in range(20))
if __name__=='__main__':
    check()
    assert len(sys.argv) in (1,3)
    part,count=map(int,sys.argv[1:]) if len(sys.argv)==3 else (0,1)
    for i,(k,g,p) in enumerate(settings):
        if i%count!=part:continue
        T=prepare(k)
        print(k,g,p,len(T),*solve(T,g*(Q//10000),p),flush=True)
