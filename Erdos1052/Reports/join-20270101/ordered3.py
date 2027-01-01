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
    if x>1000 and __import__("math").gcd(x,wheel)>1:return False
    return all(x==p or pow(p,x-1,x)==1 for p in (2,3,5,7,11))
from sympy import primerange
wheel=prod(primerange(2,1000))
def ceil(a,b):
    return (a+b-1)//b
S=1<<400
@lru_cache(None)
def chain(p,depth=5):
    if not depth: return ceil(2*S,p-1)
    return ceil(S,p)+max([chain(k*p-1,depth-1) for k in (2,4,6) if possible(k*p-1)]+[ceil(2*S,8*p-2)])
def scan(e,limit):
    y=[3**{5:5,7:7,8:11,9:13,14:19}[e]]
    for r in y:y.extend(q for q in factorint(r+1) if q>3)
    D=3**e
    d=D.bit_length()-1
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
        if sum(stats.values())>=limit or len(seq)>=50 or len(f)>24:
            pending.append((b,last));return
        stats[len(seq)]+=1
        L=max(last+1,B//A+1)
        # Necessary log contribution of the remaining odd rows
        need=ceil(S*A,W)-ceil(S,2*B)
        if need<=1: pending.append((b,last));return
        tokens=[p for p,v in f for _ in range(v)]
        n=len(tokens)
        R=max(L,ceil(2*S*(n+5),need-1)+4)
        if R<=L:return
        # enumerate starts below R; larger starts bounded using free tokens
        opts=[]
        def gen(i,u,mask):
            if u*2>R:return
            j=max(1,(L//u).bit_length())
            while (p:=(u<<j)-1)<R:
                if p>3 and p not in y and possible(p):opts.append((p,mask,j))
                j+=1
            for k in range(i,n):
                if k>i and tokens[k]==tokens[k-1]:continue
                gen(k+1,u*tokens[k],mask|(1<<k))
        gen(0,1,0)
        opts.sort()
        # DP for a suffix of options, credit baseline to all tokens
        base=ceil(2*S,R-1)
        free=2*base
        from itertools import product
        c=tokens.count(3)
        if n-c>16: pending.append((b,last));return
        assert len(set(tokens[c:]))==n-c
        dp=[0]*((c+1)<<(n-c))
        full=len(dp)-1
        todo=[]
        for p,m,j in reversed(opts):
            val=chain(p)
            if m:
                delta=val-base*m.bit_count()
                if delta>0:
                    q=(m&((1<<c)-1)).bit_count()
                    mask=m>>c
                    rest=((1<<(n-c))-1)^mask
                    h=rest
                    while True:
                        for r in range(c-q,-1,-1):
                            i=h*(c+1)+r
                            l=i+mask*(c+1)+q
                            dp[l]=max(dp[l],dp[i]+delta)
                        if not h:break
                        h=(h-1)&rest
            else:free+=val
            if dp[full]+free+n*base>=need:todo.append((p,m,j))
        for p,m,j in reversed(todo):
            nf=tuple((v,1) for i,v in enumerate(tokens) if not(m>>i&1))+((p,1),)
            visit(b+j,nf,p,seq+(p,))
    visit(d,F,3,())
    print(e,d,sum(stats.values()),dict(stats),len(pending),sorted(edges),pending[:2],flush=True)
scan(int(argv[1]),150000)
