"""Lower bound for the number of simple bases in the v3=2 remaining case."""
from outside import F, Q, lower_log, log_up
from three import prime
from math import isqrt


B = 1<<24

def generate(bound):
    # good[j] = 1 iff j is supported on 2 and the allowed primes.
    sieve = bytearray(bound+1)
    for p in range(2,isqrt(bound)+1):
        if not sieve[p]:
            sieve[p*p:bound+1:p] = b'\1'*((bound-p*p)//p+1)
    good = bytearray(bound+1)
    good[1]=1
    R = []
    for q in range(2,bound+1):
        if sieve[q]: continue
        if q in (2,5,11) or (q%3==1 and good[(q+1)//2]):
            R.append(q)
            for n in range(1,bound//q+1):
                if good[n]:
                    good[n*q]=1
    return R[1:]


def forest(R):
    # Largest odd prime divisor of p+1 inside R. Roots 5 and 11 are special.
    value = {p:[0,0] for p in R}
    total = 0
    for p in reversed(R):
        a,b=value[p]
        e = 7 if p in (5,11) else 3
        best = b+(-(-Q//p**e))
        if p not in (5,7,11):
            best=max(best,log_up(p)+a)
        r = (p+1)//2
        while r%2==0: r//=2
        if p in (5,11) or r==1:
            total+=best
            continue
        k=0
        while R[k]**2<=r:
            x=R[k]
            if r%x==0:
                while r%x==0: r//=x
                if r==1:
                    r=x
                    break
            k+=1
        assert r in value and r<p and (p+1)%r==0
        value[r][1]+=best
        if (p+1)%(r*r): value[r][0]=max(value[r][0],best)
    return F(total,Q)


def bounds(R,z):
    primes = [p for p in range(5,z+1,2) if prime(p)]
    allowed = set(R)
    num={1:1}
    den={1:1}
    for p in primes:
        r = 1 if p in allowed else 2
        for x in range(1,z//p+1):
            if x in num and x%p:
                num[x*p]=num[x]*r
                den[x*p]=den[x]*(p-r)
    G = sum(Q*num[x]//den[x] for x in num)
    upper = {y:-(-Q*num[y]//den[y]) for y in num}
    cost = 0
    for d in num:
        s=sum(upper.get(y,0) for y in range(d,z+1,d))
        cost += -(-Q*d*s//G)
    return F(Q,6*G),F(cost,Q)**2

def logupper(x):
    # x >= 1. Divide by powers of two before the atanh expansion.
    y = F(0)
    while x>=2:
        x/=2
        y+=log2
    return y+up_log(x)


def up_log(x):
    y=(x-1)/(x+1)
    return 2*(sum(y**i/i for i in range(1,18,2))+y**19/(19*(1-y*y)))

log2 = up_log(F(2))

if __name__=='__main__':
    R = generate(B)
    cost=forest(R)
    gap=lower_log(F(9,5))-F(1,2**18)-cost-F(1,B)
    print("candidate count, floor(1e9 * forest), floor(1e9 * gap)")
    print(len(R),cost*10**9//1,gap*10**9//1)
    assert len(R)==46054 and gap>F(2136,10000)
    print("z floor(1e9 * slope) floor(intercept at B) floor(left endpoint)")
    data=[]
    for z in [250,500,1000,2000,4000,8000,16000,32000]:
        m,k=bounds(R,z)
        c=k-m*B
        x=F(B)
        if data:
            a,b,t=data[-1]
            x=(c-b)/(a-m)
            assert x>t
        data.append((m,c,x))
        print(z,m*10**9//1,k//1,x//1)
    N=250_000_000
    tail=F(0)
    for i,(m,c,x) in enumerate(data):
        y=(N-c)/m
        w=min(y,data[i+1][2]) if i<len(data)-1 else y
        assert w>x
        tail+=m*logupper(w/x)+c*(1/x-1/w)
        if w==y:
            tail+=N/y
            break
    print("count bound and ceiling(1e9 * reciprocal sum bound)")
    print(N,-(-tail*10**9//1))
    assert tail<F(213,1000)<gap
    print("OK")
