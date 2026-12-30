"""Upper bounds for blocks starting at repeated prime bases and ordinary starts."""
from fractions import Fraction as F
from math import prod,isqrt
from collections import Counter
if not __debug__:raise SystemExit('assertions required')
Q=10**14
def ceildiv(x,y):return (x+y-1)//y
def charge(t):return ceildiv(Q*(6*t*t-3*t+2),6*t**3)
def sieve(y):
    ok=bytearray([1])*(y+1)
    ok[:2]=bytes(2)
    for p in range(2,isqrt(y)+1):
        if ok[p]:ok[p*p::p]=bytes((y-p*p)//p+1)
    return ok
def repeat_upper(p):
    # On exponent 2, allow every next ordinary base surviving
    # trial division by a few primes; stopping at the first composite
    # detected this way is safe. No primality is inferred.
    t=p*p
    k=0
    while t%4==1:
        t=(t+1)//2
        if any(t>r and t%r==0 for r in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)):
            break
        k+=1
    # For p>=5, even exponents >=4 that give a free arc
    # contribute <= 4*(p+1)/p**4 <= 1/p**2; odd exponents >=3
    # do not have an outgoing arc. This also covers exponent 2
    # with no ordinary successor.
    assert p>=5 and 4*(p+1)<=p*p
    return ceildiv(((2<<k)-1)*Q,p*p)
def remote(m):
    # For 2^j < p < 2^(j+1), s=max(v2(p-1),v2(p+1)) <= j+1
    # the endpoints p == 2^(j+1)-1 are included.
    # <= 2*(2^j/2^s+1) choices at a given s. Sum 2^(s+1)/2^(2j)
    # over s=2..j+1 is <= (4*j+16)/2^j.
    return ceildiv((8*m+40)*Q,1<<m)
def tails(B,m):
    Y=1<<m
    ok=sieve(Y)
    total=tail=remote(m)
    for p in range(11,Y,2):
        if ok[p]:
            w=repeat_upper(p)
            total+=w
            if p*p>B:tail+=w
    tail+=sum(ok[5:isqrt(B)+1])*ceildiv(3*Q,B-1)
    assert isqrt(B)>=7 and isqrt(B)<Y
    return total,tail

def threefree(limit,B,m,P,den):
    # log price >= 2/(B-1)
    price=ceildiv(Q,den)
    assert price*(B-1)>=2*Q
    total,tail=tails(B,m)
    print("B",B,"m",m,"P",P,"den",den,"price",price,"total11",total,"tail",tail,flush=True)
    target=69314718055990
    assert F(target,Q)+F(1,2**50)<2*sum(F(1,(2*i+1)*3**(2*i+1)) for i in range(20))
    for a in range(2,50,2):
        assert (1+F(1,2**a))*prod(F(6*i+2,6*i+1) for i in range(1,a+2))<2
    ok=sieve(2*B)
    # Mark odd prime powers, even if inadmissible.
    pp=ok.copy()
    for p in range(3,isqrt(2*B)+1,2):
        if not ok[p]:continue
        t=p*p
        while t<=2*B:
            pp[t]=1
            t*=p
    pool=[]
    choices={}
    for p in range(5,B+1,2):
        if not ok[p]:continue
        if p<=P:choices[p]=[]
        t=p;e=1
        while t<=B:
            if t%3==1:
                c=charge(t)-(price if e==1 and not pp[2*p-1] else 0)
                if c>0:
                    pool.append((c,t,p))
                    if p<=P:choices[p].append((t,e,c))
                else:assert p>P
            t*=p;e+=1
    pool.sort(reverse=True)
    qs=list(choices)
    # Precompute all small-prime divisibility information for later rows.
    table=[]
    for c,t,p in pool:
        factors=[]
        for q in qs:
            if (t+1)%q:continue
            x=t+1;j=0
            while x%q==0:
                x//=q;j+=1
            factors.append((q,j))
        table.append((c,t,p,factors))
    print("pool",len(pool),flush=True)
    nodes=Counter();closed=Counter()
    def go(base,table,cap,i):
        nodes[i]+=1
        score=base
        used=Counter();unrestricted=set()
        for c,t,p,fs in table:
            if p in unrestricted:continue
            first=0
            for q,j in fs:
                if q in cap:
                    if j>cap[q]:break
                    if not first:first=q
            else:
                if first:
                    if used[first]>=cap[first]:continue
                    used[first]+=1
                else:unrestricted.add(p)
                score+=c
                if score>=target:break
        if score<target:
            closed[i]+=1
            return score
        if i==len(qs):raise ValueError((i,cap,base,score))
        q=qs[i]
        table=[r for r in table if r[2]!=q]
        # Components > B already covered by the tail estimates.
        best=go(base,table,cap,i+1)
        for t,e,c in choices[q]:
            cp=cap.copy()
            for r in cap:
                x=t+1
                while x%r==0:
                    x//=r
                    cp[r]-=1
            if any(v<0 for v in cp.values()):continue
            cp[q]=e
            best=max(best,go(base+c,table,cp,i+1))
        return best
    upper=go(tail+price*limit,table,{},0)
    print("nodes",sum(nodes.values()),"closed",sum(closed.values()),"max.depth",max(nodes),"max.upper",upper)
    assert upper<target
    print("PASS 3-free: ordinary starts >=",limit+1)
if __name__=='__main__':
    threefree(2000,262144,20,139,110000)
    threefree(2000,229376,20,151,112000)
