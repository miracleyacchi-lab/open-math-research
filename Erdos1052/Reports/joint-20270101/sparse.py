from joint import *
from functools import lru_cache
@lru_cache(None)
def up(p,n):
    if p>10000:return F(1,p-1)
    K=min(2*p,512,2*n)
    best=F(2,K*p-2)
    k=2
    while k<K:
        r=k*p-1
        if prime(r):best=max(best,loghi(r)+up(r,n))
        k*=2
    return best
for n in [7,8,10,19,20,22,132,135,140,150]:
    B=sum(loghi(p)+up(p,n) for i in range(3,19) if prime(p:=2**i-1))+F(4,2**18)
    A=B+F(2*n,(n-1)**2)+F(1,n*n)+F(1,2**20)
    T=A+loghi(3)
    D=T+max([F(2,100)]+[loghi(r)+up(r,n) for r in range(11,102,6) if prime(r)])
    E=T+loghi(5)+up(5,n)-loghi(7)-up(7,n)
    print(n,*[int(x*10**6)+1 for x in (A,T,D,E)])
