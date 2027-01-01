from joint import *
from functools import lru_cache
@lru_cache(None)
def up(p):
    if p>10000:return F(1,p-1)
    K=min(2*p,512)
    best=F(2,K*p-2)
    k=2
    while k<K:
        r=k*p-1
        if prime(r):best=max(best,loghi(r)+up(r))
        k*=2
    return best
base=sum(loghi(p)+up(p) for i in range(3,19) if prime(p:=2**i-1))+F(4,2**18)
T=base+loghi(3)
print(int(base*10**6)+1,int(T*10**6)+1)
for a in (0,3,11,17,23,29,41,47,53,59,71,83,89,101):
    u=base if a==0 else T if a==3 else T+loghi(a)+up(a)
    for n in range(4,10001):
        if u+F(2*n,(n-1)**2)+F(1,n*n)+F(1,2**20)<loglo(1):
            print(a,n)
            break
print('uniform beyond 101',T+F(2,100)+F(264,131**2)+F(1,132**2)+F(1,2**20)<loglo(1))
print('all small options',[r for r in range(5,102,6) if prime(r)])
five=T+loghi(5)+up(5)
print('no 7 and parent 5',int((five-loghi(7)-up(7)+F(264,131**2)+F(1,132**2)+F(1,2**20))*10**6)+1)
