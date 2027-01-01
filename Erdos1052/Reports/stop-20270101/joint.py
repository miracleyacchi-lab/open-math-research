from fractions import Fraction as F
from functools import lru_cache
from math import isqrt,prod
def prime(n):
    return n>3 and all(n%i for i in range(3,isqrt(n)+1,2))
def odd(n):
    for r in (2,3):
        while n%r==0:n//=r
    return n
def loghi(p):
    return F(1+int((loglo(p)+F(3,(2*p+1)**15))*10**16),10**16)
def loglo(p):
    return 2*sum(F(1,i*(2*p+1)**i) for i in range(1,14,2))
@lru_cache(None)
def above(p,X):
    if p>50000:return F(1+10**16//(p-1),10**16)
    K=min(2*p,2048)
    ans=F(2,max(K*p-2,X))
    for k in range(2,K,2):
        r=k*p-1
        if r>X and odd(k)==1 and prime(r):
            ans=max(ans,loghi(r)+above(r,r))
    return F(1+int(ans*10**16),10**16)
def tail(X):
    t=F(6,2**22)+F(6,3**15)
    for i in range(1,23):
        for j in range(15):
            p=2**i*3**j-1
            if p>X and (p>10000000 or prime(p)):t+=loghi(p)+above(p,p)
    return t
def evaluate():
    limit=64
    T=tail(limit)+F(1,2**97)+F(1,3**97)
    states=[((),(),F(0),F(0))]
    for p in range(5,limit+1,2):
        if not prime(p):continue
        v=odd(p+1)
        l,r=loglo(p),loghi(p)
        states+=[(s+(p,),tuple(x for x in u if v%x)+(p,),a+l,b+r) for s,u,a,b in states if prod(u)%v==0 and a+l<F(693148,1000000)]
    for roots in [(),(5,),(7,),(5,7),(5,7,11)]:
        best={}
        rejected=F(0)
        sol=[]
        for s,u,a,b in states:
            if not set(roots)<=set(u):continue
            upper=b+T+sum(above(p,limit) for p in u if p not in roots)
            for p in (5,7,11,17,23,31,47,53,0):
                if p not in s:best[p]=max(upper,best.get(p,0))
            if upper>=loglo(1):sol.append((s,u))
            else:rejected=max(rejected,upper)
        print('rejected ceiling',int(rejected*10**6)+1)
        print('roots',roots,'count',len(sol),'upper x 1e6', {p:int(x*10**6)+1 for p,x in best.items()})
        if sol:print('mandatory',sorted(set.intersection(*(set(s) for s,u in sol))))
        if len(sol)<10:print(sol)
    print('ln(2) lower x 1e6',int(loglo(1)*10**6))
if __name__=='__main__':evaluate()
