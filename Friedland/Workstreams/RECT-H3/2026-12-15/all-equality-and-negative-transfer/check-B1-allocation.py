"""Exact arithmetic, allocation and scalar-gate regression for B1; not a Lean proof."""
from collections import Counter
from functools import lru_cache

def cd(x, y):
    return (x + y - 1) // y

def T(d):
    return d*(d-1)//2

@lru_cache(None)
def gain(d, mask, r):
    # Exact G7 gain beyond d radial tests, computed from the first label.
    if not r or d == 1:
        return 0
    n = d-1
    if not mask & 1:
        return gain(n, mask>>1, r)
    values = [2*r-1+gain(n,mask>>1,r), r-1+(n if r>=2 else 0)+gain(n,mask>>1,r-1)]
    if r >= 2:
        values.append((2*n if r>=3 else n)+gain(n,mask>>1,r-2))
    return min(values)

def star_check(limit):
    checked = 0
    for d in range(2, limit+1):
        for r in range(1, 2*d+1):
            emax = d*(d-1)
            full = emax - (2*d-r)**2//4
            assert gain(d, (1<<(d-1))-1, r) == full
            for mask in range(1<<(d-1)):
                e = sum(2*(d-1-i) for i in range(d-1) if mask>>i & 1)
                assert gain(d, mask, r)*emax >= full*e
                checked += 1
    return checked

def formats(bound):
    # Every possible c, not just the maximum c at a given (a,b,t).
    for b in range(4,bound+1):
        for a in range(4,b+1):
            L = a+b-2
            for t in range(4,a+1):
                E = t*(L-t+1)
                R = a*b-E
                lo = max(b+1, (R-1)*L//(E+1)+1)
                hi = min((a-1)*(b-1)-1, R*L//E)
                for c in range(lo,hi+1):
                    if R<t*c and cd(t*c-R,t-1)*L>t*c:
                        assert R==cd(a*b*c,L+c)
                        yield a,b,c,t

def audit(a,b,c,t,full):
    L = a+b-2
    R = cd(a*b*c,L+c)
    E = a*b-R
    n,j = divmod(t*c-R,t-1)
    s = t-j
    v = c-n-1
    l = t-s//2
    D = E-L
    H = E-s*(L-s+1)
    assert R==n+s+t*v and n>=2 and 2<=s<t and H==j*(L-t-s+1)
    assert R>=L+1 and a>=2*t+1 and L>=4*t
    bridges = cd(n,2) if D%2 else 0
    special = bool(bridges and n==2)
    if special:
        assert (t,s)==(4,2)
    B = 0 if special else bridges
    partial_paired = bool(bridges and n%2)
    if bridges:
        assert H%2 == n%2
    m = H//2 if partial_paired else cd(H,2)
    q = cd(m,T(l))
    assert q*(t-1)<=L-2 and v-B-q>=n
    waste = v*T(t)+T(s)-bridges-m-n*(D//2)
    assert waste>=0
    if not full:
        return
    # Source indices 0..n-1 (singletons), n (partial);
    # group n+1..n+v (full donors), destination c means waste.
    slots = [D//2]*n+[m]+[0]*v+[waste]
    routed = {}
    ordinary = [set() for _ in range(n+1)]
    paired = set()
    def send(g,w,k):
        assert (g,w) not in routed and g!=k
        routed[g,w]=k
        slots[k]-=w
        assert slots[k]>=0
        if k!=c:
            ordinary[k].add(g)
    for i in range(bridges):
        g = n if special else n+1+i
        pair = (2*i,2*i+1)
        assert g not in pair
        routed[g,1]=pair
        paired.update(pair)
        if not special:
            for w in range(2,t):
                send(g,w,2*((i+1)%bridges))
    if not special:
        for w in range(1,s):
            send(n,w,1)
    for g in range(n+1+B,n+1+B+q):
        for w in range(l-1,0,-1):
            if slots[n]>=w:
                send(g,w,n)
    assert slots[n]==0
    for w in range(t-1,0,-1):
        k = 0
        for g in range(n+1+B,c):
            if (g,w) in routed:
                continue
            while slots[k]<w:
                k+=1
            send(g,w,k)
    assert not any(slots) and len(routed)==v*(t-1)+s-1
    for (g,w),dest in routed.items():
        if isinstance(dest,tuple):
            x,y = dest
            assert w==1 and g not in ordinary[x] | ordinary[y]
            assert x not in ordinary[y] and y not in ordinary[x]
    for k in (0,n):
        sz = 1 if k==0 else s
        A,C = a-sz,b-sz
        d = t-sz//2
        e = 2*(m if k==n else D//2)
        assert A>=2*d and R-sz-1>=A+C-1
        for r in range(2,A+1):
            delta = max(0,2*d-r)**2//4
            extra = int(k in paired and r==2)
            assert e*delta <= ((A-r)*(C-r)-extra)*d*(d-1)
    return special, partial_paired, H%2 and not partial_paired, R*L==c*E, bool(bridges)

def main():
    assert __debug__
    print("G7 masks and ranks, d<=12:",star_check(12))
    count = Counter()
    cases = set()
    for a,b,c,t in formats(180):
        ans = audit(a,b,c,t,b<=60)
        count['arithmetic']+=1
        if b<=60:
            count['assignment']+=1
            for flag,name in zip(ans,['special','partial_bridge','rounded_partial','perfect','bridged']):
                count[name]+=int(flag)
            cases.add(t)
            if (a,b,c,t)==(9,12,13,4):
                print("9x12x13 t=4 PASS")
    print("All strict B1: arithmetic b<=180; explicit assignments and gates b<=60.")
    print(dict(sorted(count.items())))
    print("Assignment t range:",min(cases),max(cases))

if __name__=="__main__":
    main()
