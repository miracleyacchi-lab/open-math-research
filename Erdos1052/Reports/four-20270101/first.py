from joint import *
L=loglo(1)
T=tail(64)+F(1,2**97)
B=[((),(),F(0),F(0))]
for p in range(5,65,2):
    if not prime(p):continue
    v=odd(p+1)
    if v%5==0 or v%7==0 or v%11==0:continue
    l,r=loglo(p),loghi(p)
    B+=[(s+(p,),tuple(x for x in u if v%x)+(p,),a+l,b+r)for s,u,a,b in B if prod(u)%v==0 and a+l<F(693148,10**6)]
def v3(x):
    t=0
    while x%3==0:t+=1;x//=3
    return t
base=[(b+T+F(1,3**(5 if sum(v3(p+1) for p in s)<=7 else 11))+sum(above(p,64) for p in u if p>11),s,u)for s,u,a,b in B if {5,7}<=set(u)]
P=(5,7,11)
def mask(r):
    return tuple(p for p in P if (r+1)%p==0)
def valid(r):
    v=odd(r+1)
    return all(v%(q*q) for q in range(5,isqrt(v)+1))
R=[r for r in range(65,10001,2) if prime(r) and mask(r) and valid(r)]
def cap(r):
    return loghi(r)+above(r,r)
weights={r:cap(r) for r in R}
def solve(roots,shared=False):
    def ok(r):
        m=mask(r)
        if set(m)&set(roots):return False
        if not shared and 5 in m and 7 in m:return False
        if shared and ((5 in m)!=(7 in m)):return False
        return True
    small=[p for p in range(5,65,2) if prime(p) and mask(p) and valid(p) and ok(p)]
    found=set(small)
    for w,s,u in base:
        active=set(P).intersection(u)-set(roots)
        if w+F(2*len(active),64)<L:continue
        assert w+F(2*len(active),10000)<L
        dp={frozenset():F(0)}
        for r in reversed(R):
            if not ok(r):continue
            m=frozenset(mask(r))
            v=odd(r+1)
            if any(v%p==0 and p not in u for p in range(5,65,2) if prime(p)):continue
            penalty=sum(above(p,64) for p in u if p>11 and v%p==0)
            gain=weights[r]-penalty
            for b,x in list(dp.items()):
                if m&b:continue
                z=gain+x
                if w+z+F(2*len(active-(b|m)),10000)>=L:found.add(r)
                dp[b|m]=max(dp.get(b|m,z),z)
    print('direct',roots,'shared',shared,'count',len(found),'max',max(found))
    print(sorted(found))
if __name__=='__main__':
    print('base upper x 1e9',int(max(base)[0]*10**9)+1)
    for roots in [(5,7),(5,),(7,),()]:solve(roots)
    solve((),True)
