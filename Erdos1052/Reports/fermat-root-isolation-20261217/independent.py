from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
B=2**20
s=bytearray(b'\1')*(B+2);s[:2]=b'\0\0'
for p in range(2,isqrt(B+1)+1):
    if s[p]:s[p*p::p]=b'\0'*((B+1-p*p)//p+1)
pr=[p for p in range(2,isqrt(B+1)+1) if s[p]]
# Trial factorization, vertex sets, set-partition DP rather than mask products.
def children(p):
    n=p+1
    for q in (2,5):
        while n%q==0:n//=q
    a=[]
    for q in pr:
        if q*q>n:break
        while n%q==0:a.append(q);n//=q
    if n>1:a.append(n)
    return a
cl={};leaves=[]
for p in range(7,B+1,6):
    if not s[p]:continue
    c=children(p)
    if not all(q in cl for q in c):continue
    v={p}; l=set();ok=True
    for q in c:
        vs,ls=cl[q]
        if v&vs:ok=False;break
        v|=vs;l|=ls
    if not ok:continue
    if not c:l={p};leaves.append(p)
    cl[p]=(frozenset(v),frozenset(l))
assert len(cl)==1673 and len(leaves)==24
vals={p:prod(F(q+1,q) for q in vs)*F(B+1,B-1) for p,(vs,_) in cl.items()}
w=F(7,36)
for n in range(10,B+2,10):
    if n%3!=2:continue
    z=n
    for q in (2,5):
        while z%q==0:z//=q
    if z==1:w-=F(2,n)
U=w+F(4,3*B);assert U==F(12124939,921600000000)
def cap(ban):
    by={}
    for p,(vs,ls) in cl.items():
        if not vs&ban:by[ls]=max(by.get(ls,F(0)),vals[p])
    opt={p:[] for p in leaves}
    for ls,v in by.items():
        if len(ls)>1 and all(frozenset({p}) in by for p in ls) and v<=prod(by[frozenset({p})] for p in ls):continue
        for p in ls:opt[p].append((ls,v))
    @lru_cache(None)
    def dp(rem):
        if not rem:return F(1)
        p=min(rem);out=dp(rem-{p})
        for ls,v in opt[p]:
            if ls<=rem:out=max(out,v*dp(rem-ls))
        return out
    return F(4,3)*dp(frozenset(leaves))/(1-U)
C=cap({7,13})*F(16,13)
assert C<F(1981882,1000000)
for a,p in [(8,257),(16,65537),(32,193),(64,129)]:
    assert C*F(2**a+1,2**a)*F(p+1,p)*F(5**6+1,5**6)<2
    print('exclude v2(e)=1',a,p,float(C*F(2**a+1,2**a)*F(p+1,p)*F(5**6+1,5**6)))
for p in (7,13,19,31,37,61,73,103,127,199,397,487,499,997,1279):
    v=cap({79,157,313,p})*F(320,313)*F(2**20+1,2**20)*F(2**21+2,2**21+1)*F(5**41+1,5**41)
    assert v<2;print('forced high s',p,float(v))
assert s[257] and s[65537] and not s[65] and not s[129]
def path(z):
    def visit(x,f,d):
        if d==3:return [f*F(x+1,x-1)]
        a=f*F(x+1,x);out=[a*F(14*x,14*x-2)]
        for k in (2,8):
            y=k*x-1
            if s[y]:out+=visit(y,a,d+1)
        return out
    return max(visit(z,F(1),0))
P=F(4,3)*prod(path(p) for p in (7,31,127))*F(3072,3071)
assert P==F(52613349376,29841745383)
for q,d in [(7,F(2,9)),(11,F(13,180)),(13,F(4,117)),(17,F(4,54))]:
    v=P/(path(7) if q==7 else 1)/(1-d)*F(q*q+1,q*q)
    assert v<F(1917,1000) and v*F(258,257)*F(257,256)<2 and v*F(34,33)*F(65537,65536)<2
    print('other repeated prime cap',q,float(v))
# Cross multiplication of the active-support gap inequality.
b=2**41
assert (2**39+1)*(2*2**35-1)*b*b < 2*2**39*2**35*(b-10)*(b-1)
print('PASS',len(cl),len(leaves),U)
