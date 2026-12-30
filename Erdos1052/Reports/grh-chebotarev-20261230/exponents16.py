"""Single split prime, testing 11 <= x <= e <= 16 by two-source projection."""
from fractions import Fraction as F
from math import prod
from functools import lru_cache
from math import gcd
import sys
if not __debug__:raise RuntimeError("assertions required")
def subsets(r):
    v=[((),1)]
    for t in r:v+=[(s+(t,),b*t) for s,b in v]
    return v
@lru_cache(300000)
def possible_prime(q):
    if q<2:return False
    for r in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        if q%r==0:return q==r
    return all(pow(a,q-1,q)==1 for a in (2,3,5,7,11))
@lru_cache(200000)
def maybe(q):
    if possible_prime(q):return True
    for r in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        if q%r==0:
            while q%r==0:q//=r
            return q==1
    # The prime base of a remaining genuine power is >=101.
    # Checking a prime divisor of its exponent suffices.
    for e in range(2,q.bit_length()//6+1):
        if e in (4,6,8,9,10,12,14,15,16):continue
        v=rootfloor(q,e)
        if v**e==q:return True
    return False
def extension(S,R,L,U):
    # Increasing rows. R maps unused labels to the set of tree labels. Placeholder composites only enlarge the list.
    yield S,R
    for ch,b in subsets(tuple(R)):
        c=2*b
        while c-1<=L:c*=2
        while c-1<=U:
            q=c-1
            if maybe(q) and all(gcd(q,v)==1 for v in S):
                tree=frozenset([q]).union(*(R[t] for t in ch))
                RR={r:v for r,v in R.items() if r not in ch}
                RR[q]=tree
                yield from extension(S|{q},RR,q,U)
            c*=2
def score(S):
    return prod((F(p+1,p) for p in S),start=F(1))
def pure():
    old=[(frozenset(),{})]
    for m in range(4,64):
        B=1<<m;L=0 if m==4 else B//2
        new=[]
        for T,P in old:
            for S,R in extension(T,P,L,B):
                g=score(S)
                if g<2 and g >= 2*F(B-2*len(R)-11,B):
                    new.append((S,R))
        yield m,new
        if not new:return
        old=new
    raise RuntimeError("pure frontier still open")
def rootfloor(a,k):
    if k==1:return a
    lo=0;hi=1<<((a.bit_length()+k-1)//k)
    while hi-lo>1:
        md=(lo+hi)//2
        if md**k<=a:lo=md
        else:hi=md
    return lo

def project(m,S,R,X):
    # Isolate p from the binary-source product.
    B=1<<m
    g=score(S)
    for ch,_ in subsets(tuple(R)):
        T=frozenset().union(*(R[r] for r in ch))
        H=score(T)
        for x in range(11,X+1):
            for d in range(m*x,(m+1)*x):
                # H < p^x / 2^d < 2H/g
                lo=max(B,rootfloor(int(H*(1<<d)),x))
                hi=min(B*2,rootfloor(int((H/g)*(2<<d)),x))
                for p in range(lo+1,hi+1):
                    if possible_prime(p):yield p,x,T,S-T

def v2(n):return (n&-n).bit_length()-1
def frontier(T):
    return tuple(sorted(t for t in T if not any((q+1)%t==0 for q in T)))
def divisors(R,B):
    # tuples of low children with product <= B
    yield (),1
    for i,p in enumerate(R):
        if p>B: break
        for C,f in divisors(R[i+1:],B//p):yield (p,)+C,f*p
@lru_cache(200000)
def choices(p,z,R,L,B):
    out=[]
    for C,b in divisors(R,(B+1)//2):
        for j in range(z+1):
            if b*2>B+1:break
            h=max(1,((L+1)//b).bit_length())
            while (r:=(b<<h)-1)<=B:
                if r%p and maybe(r):
                    out.append((r,C,j,h))
                h+=1
            b*=p
    return out

def children(p,z,R,L,B,h):
    yield (),z,R,h
    for q,C,j,k in choices(p,z,R,L,B):
        F=tuple(t for t in R if t not in C)+(q,)
        for path,Z,V,H in children(p,z-j,F,q,B,h+k):
            yield (q,)+path,Z,V,H


@lru_cache(500000)
def near(b,m):
    B=1<<m
    h=max(1,((B+1)//b).bit_length())
    while (r:=(b<<h)-1)<B*1024:
        if maybe(r):return r
        h+=1
    return B*1024
def high(p,R,m,H):
    B=1<<m
    cutoff=B*1024
    # high path starts >= cutoff cost at most H/cutoff (count vertices)
    # remaining start with no low child: form 2^k p^w-1
    b=1
    cost=F(0)
    while 2*b<=cutoff:
        h=max(1,((B+1)//b).bit_length())
        while (r:=(b<<h)-1)<cutoff:
            if maybe(r):cost+=F(2,r-1)
            h+=1
        b*=p
    low={}
    for C,b in divisors(R,cutoff//2):
        if not C: continue
        val=low.get(C[0],cutoff)
        while 2*b<=val:
            val=min(val,near(b,m));b*=p
        if val<cutoff:low[C[0]]=val
    return cost+sum(F(2,r-1) for r in low.values())+F(H,cutoff)

def search_odd(p,x,O=frozenset(),m=1,maxn=1000000):
    u=(p**x).bit_length()
    h=sum(v2(t+1) for t in O)
    n=0
    sol=set()
    def walk(R,H,pc,e,m,A):
        nonlocal n
        n+=1
        if n>maxn or m>=500:raise ValueError((p,x,O,n,m,H,pc,e,A))
        if H<0 or e>16:return
        base=prod(R)<<(H+1)
        delta=base-pc
        if delta<=0:return
        if delta==1 and e>=2 and m>=1 and H+1==(1 if e%2==0 else v2(p+1)):
            sol.add((p,x,e,tuple(sorted(A))))
        if H==0:return
        B=1<<m
        # cannot fill the whole residual with the p-power while adding more
        if delta==1:
            if (p-1)*B>H*base*p:return
            if F(p-1,p*base)>high(p,R,m,H):return
        else:
            if (delta-1)*B>H*base:return
            if F(delta-1,base)>high(p,R,m,H):return
        z=min((m+2)*H,16-e)
        for ns,Z,V,h in children(p,z,R,B,2*B,0):
            if h>H or any(gcd(q,prod(A+ns)//q)>1 for q in ns):continue
            walk(V,H-h,pc*(p**(z-Z)),e+z-Z,m+1,A+ns)
    walk(frontier(O),u-1-h,p**x,x,m,tuple(O))
    return n,sol

def run(shard,parts):
    k,X=4,16
    assert 0<=shard<parts
    def audit(m,batch,size):
        results=set()
        nodes=peak=0
        for p,x,O in sorted(batch,key=lambda v:(v[0],v[1],sorted(v[2]))):
            n,s=search_odd(p,x,O,m)
            nodes+=n
            results.update(s)
            peak=max(peak,n)
        print('batch',m,size,len(batch),nodes,peak,len(results),flush=True)
        for p,x,e,A in sorted(results):
            print('row',p,x,e,*A,flush=True)

    if shard==0:
        audit(1,[(p,x,frozenset()) for p in range(3,1<<k,2)
                 if possible_prime(p) for x in range(11,X+1)],1)
    for m,P in pure():
        if shard==0:print('prefix',m,len(P),flush=True)
        if m>=k and m%parts==shard:
            batch={(p,x,O) for S,R in P for p,x,T,O in project(m,S,R,X)}
            audit(m,batch,len(P))
    print('complete',shard,parts,flush=True)

if __name__=='__main__':
    run(*(map(int,sys.argv[1:]) if sys.argv[1:] else (0,1)))
