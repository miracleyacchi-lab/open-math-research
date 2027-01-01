from math import prod
from functools import lru_cache
from collections import Counter
from sys import argv
from sympy import factorint
@lru_cache(None)
def prime(n):
    if n==2: return True
    assert n>2 and n%2
    F=factorint(n-1)
    assert prod(p**e for p,e in F.items())==n-1
    from math import gcd
    for p in F:
        assert prime(p)
        assert any(pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//p,n)-1,n)==1 for a in range(2,10000))
    return True
@lru_cache(None)
def possible(x):
    # one-sided composite test
    return all(x==p or pow(p,x-1,x)==1 for p in (2,3,5,7,11))
def ceil(a,b):
    return (a+b-1)//b
S=1<<180
@lru_cache(None)
def chain(p,depth=5):
    if not depth: return ceil(2*S,p-1)
    return ceil(S,p)+max([chain(k*p-1,depth-1) for k in (2,4,6) if possible(k*p-1)]+[ceil(2*S,8*p-2)])
def scan(d,limit):
    D=2**d+1
    F=tuple(sorted(factorint(D).items()))
    assert prod(p**v for p,v in F)==D
    assert all(prime(q) for q,e in F)
    edges=set()
    pending=[]
    stats=Counter()
    def visit(b,f,last,seq):
        W=prod(p**v for p,v in f)
        B=1<<b
        A=W-B
        if A==1 and seq:
            assert all(prime(p) for p in seq)
            assert D*(1<<b)*prod(seq)==(1<<d)*((1<<b)+1)*prod(p+1 for p in seq)
            edges.add((b,seq))
            return
        if A<=0: return
        if sum(stats.values())>=limit or len(seq)>=30 or len(f)>24:
            pending.append((b,last));return
        stats[len(seq)]+=1
        L=max(last+1,B//A+1)
        # Necessary log contribution of the remaining odd rows
        need=ceil(S*A,W)-ceil(S,2*B)
        if need<=0: pending.append((b,last));return
        V=tuple(v for p,v in f)
        @lru_cache(None)
        def divis(v):
            if not v: return ((1,()),)
            p=f[len(v)-1][0]
            return tuple((u*p**e,t+(e,)) for u,t in divis(v[:-1]) for e in range(v[-1]+1))
        def upper(X):
            i=max(2,X.bit_length())
            # 2^i-1 >= X
            z=sum(chain((1<<j)-1) for j in range(i,i+13) if possible((1<<j)-1))
            z+=ceil(8*S,1<<(i+13))
            if len(f)>6: return z+sum(V)*ceil(2*S,X-1)
            @lru_cache(None)
            def best(u):
                j=max(1,((X)//u).bit_length())
                m=2**j*u-1
                while m<X: m=2*m+1
                for _ in range(12):
                    if possible(m): return chain(m)
                    m=2*m+1
                return ceil(2*S,m-1)
            @lru_cache(None)
            def pack(v):
                return max((best(u)+pack(tuple(a-b for a,b in zip(v,t))) for u,t in divis(v) if u>1),default=0)
            return z+pack(V)
        if upper(L)<need:return
        R=L
        while upper(R)>=need:
            R*=2
            if R.bit_length()>170:pending.append((b,last));return
        if len(f)>10: pending.append((b,last));return
        for u,t in divis(V):
            j=max(1,(L//u).bit_length())
            while (p:=(u<<j)-1)<R:
                if p>=L and possible(p):
                    nf=tuple((q,v-e) for (q,v),e in zip(f,t) if v>e)+((p,1),)
                    visit(b+j,nf,p,seq+(p,))
                j+=1
    visit(d,F,2,())
    print(d,sum(stats.values()),max(stats,default=0),len(pending),sorted(edges),pending[:2],flush=True)
for d in range(int(argv[1]),int(argv[2])+1):scan(d,int(argv[3]))

