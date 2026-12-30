"""Join the integer bounds and confirm all reported implications."""
from fractions import Fraction as F
from math import gcd,prod
from tail import read,root,Q
from weights import check,settings,up,Q as W,B
if not __debug__:raise RuntimeError("enable assertions")
check()
data={}
for line in (root/'tail.log').read_text().splitlines():
    k,m,p,a,b,w,s=map(int,line.split())
    assert s==p+a+b+w
    data[k]=(m,a+b+p,w)
table={}
for (k,g,p),line in zip(settings,(root/'weights.log').read_text().splitlines(),strict=True):
    j,r,l,n,m,t,h,value=map(int,line.split())
    assert (j,r,l)==(k,g,p) and m>=t>0 and n>h>0
    table[k]=value
def bound(k,penalty):
    # log 2 - binary contribution > goal. Leaves outside the short set are absorbed separately.
    slack=F(69314718055990-table[k],W)-F(4,B)-penalty
    c=F(up(W,k),W)
    return slack//c+1
best={}
for f in ('w3.log','w4.log','w6.log','w10.log'):
    for length,bits,window in read(f):
        m,tail,w=data[length]
        assert m==bits and window[1]==w
        # Here window entries are rounded upper bounds for min(1/k,2/(x-1)).
        # Our lambda is ceil(W/k)/W. Add the maximum rounding loss once PER capped x.
        def penalty(k):
            return F(tail+window[k],Q)+F(2*k,W)
        n,k=max((bound(k,penalty(k)),k) for k in table)
        if n>0:print("split_only_leaves_by_length",length-1,n,"price",k)
        best[length-1]=n
print("split_only_leaves_by_length",39,max((bound(k,F(22968,10**15)),k) for k in table))
allbest=max((bound(k,0),k) for k in table)
print("split_only_leaves_all",allbest)
assert best[3]>=200 and best[5]>=1300 and best[10]>=1900
assert F(28,10**12)-F(1,2**39)-F(22968,10**15)>F(32,10**13)
def factor(n):
    p=2;f={}
    while p*p<=n:
        while n%p==0:n//=p;f[p]=f.get(p,0)+1
        p+=1
    if n>1:f[n]=1
    return f
for n in [6,60,90,87360,146361946186458562560000]:
    F0=factor(n)
    E=2**F0[2]
    T={p**e for p,e in F0.items() if p>2}
    assert prod(t+1 for t in T|{E})==2*n
    lines={p:sorted(t for t in T|{E} if (t+1)%p==0) for p in F0 if p>2}
    S={p for p in lines if len(lines[p])>=2}
    H=set()
    lens={}
    for t in sorted(T):
        if (t+1)//2 in T:continue
        u=t;l=1
        while 2*u-1 in T:u=u*2-1;l+=1
        lens[t]=(u,l)
        for p in S:
            if (t+1)%p:continue
            H.add(t)
            d=1
            while pow(2,d,p)!=1:d+=1
            assert l<=d and ((l==d)==(u%p==0))
    for p in S:assert sum(u%p==0 for u,l in lens.values())==1
    print("example",n,"split",sorted(S),"odd suppliers",sorted(H),"chains",lens)
