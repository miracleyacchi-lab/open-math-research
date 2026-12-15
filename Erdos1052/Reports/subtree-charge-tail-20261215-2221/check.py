from fractions import Fraction as F
from math import prod
from itertools import product

def factor(n):
    r={}; d=2
    while d*d<=n:
        while n%d==0:r[d]=r.get(d,0)+1;n//=d
        d+=1
    if n>1:r[n]=1
    return r

def check_tree(children,m,values):
    def tree(v): return {v}|set().union(*(tree(w) for w in children[v]))
    def leaves(v): return {v} if not children[v] else set().union(*(leaves(w) for w in children[v]))
    def b(v): return prod(m[x] for x in tree(v))//(max(values[x] for x in leaves(v))+1)
    for v in children:
        S=tree(v); l=max(values[x] for x in leaves(v)); M=prod(m[x] for x in S)
        f=prod(F(values[x]+1,values[x]) for x in S)
        assert M==values[v]*f and M%(l+1)==0
        assert b(v)>=2**(len(S)-1)
        for w in children[v]:assert b(v)>=m[v]*b(w)
        if children[v] and f<2: assert F(2,values[v]-1)<=2*f/(b(v)*l)
    if prod(F(x+1,x) for x in values.values())<2 and len(set(values.values()))==len(values):
        for t in [2,3,4,8,16,32,64,128,1024]:
            assert sum((F(1,values[v]) for v in children if b(v)>=t),F(0))<F(176,75*t)

known=[6,60,90,87360,146361946186458562560000]
for n in known:
    f=factor(n);assert prod(p**e+1 for p,e in f.items())==2*n
    P={p for p,e in f.items() if p>2 and e==1};ch={p:set(factor(p+1))&P for p in P}
    check_tree(ch,{p:(p+1)//prod(ch[p]) for p in P},{p:p for p in P})
# synthetic integer tree, not actual primes/UPNs; check exact cancellation and monotonicity.
ch={0:[],1:[],2:[],3:[0,1],4:[2],5:[3,4]}
count=0
for ms in product((2,4,10,16),repeat=6):
    if any(ms[i]<4 for i in range(3)): continue
    m=dict(enumerate(ms)); vals={}
    for v,cs in ch.items():vals[v]=m[v]*prod(vals[c] for c in cs)-1
    check_tree(ch,m,vals);count+=1
s=F(1,3)+F(1,7)+F(1,31)+F(1,127)+F(8,3*2**11)
assert s<F(13,25)
for b,c,k in [(38,F(13,25)+F(1,3),42),(37,F(13,25)-F(1,3)+F(1,14),39)]:
    r=2*(F(1,2**37)+F(1,5**41)+2*c/2**b+F(173,2*(2**50-2))+F(3,14)*F(8,3*2**41)+F(42,25*2**k))
    assert r<F(1,2**35);print('ratio',b,k,float(r*2**35))
assert 2*(F(1,2**37)+F(1,2**39)+2*(F(13,25)+F(1,3))/2**39)<F(1,2**35)
for h,d in [(11,23),(23,47),(29,233),(37,223)]:assert 1<d<2**h-1 and (2**h-1)%d==0
ls=[3,7,31,127,8191,131071]
for L in (ls,ls[1:]):
    P=prod(L);Q=sum(P//l for l in L);assert (10-F(2,P))*Q>2**42
assert 2*5**16>2**38 and 2**36*5>2**38 and 2**35*5>2**37
print('actual forests',len(known),'synthetic trees',count,'PASS')
