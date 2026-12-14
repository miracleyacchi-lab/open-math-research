from math import prod
from itertools import product

def factor(n):
    f={}; p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    if n>1:f[n]=f.get(n,0)+1
    return f

def mu(n):
    f=factor(n)
    return 0 if any(e>1 for e in f.values()) else (-1)**len(f)

def divisors(n):
    return [prod(p**e for p,e in zip(factor(n),es)) for es in product(*(range(k+1) for k in factor(n).values()))]

def packet_mod(m,j,v,M):
    a=2**v*3**(j-1); r=1
    for z in divisors(m):
        u=mu(m//z)
        if not u:continue
        x=pow(2,a*z,M); q=(x*x-x+1)%M
        r=r*(q if u==1 else pow(q,-1,M))%M
    return r

count=0
for m in range(2,1600):
    if m%2==0 or m%3==0 or len(factor(m))%2==0:continue
    s=m//prod(factor(m))
    for v in (1,2,3):
        for j in (1,2,3):
            t=2**v*3**(j-1)*s
            assert packet_mod(m,j,v,2**(t+2))==1+2**t
            assert packet_mod(m,j,v,5)==1
            # use residue arithmetic to check every step of the forced chain
            r=1+2**t; M=2**(t+2)
            for _ in range(t-1):
                assert r%4==1
                r=(r+1)//2; M//=2
            assert r%8==3 and (r+1)%8==4
            count+=1
print('modular packet and forced chain cases:',count)
count=0
for m in range(1,1600,2):
    f=factor(m); D=sum(len(factor(d))%2 for d in divisors(m))
    assert 2*D==prod(k+1 for k in f.values())-prod(1-k for k in f.values())
    count+=1
print('odd divisor count cases:',count)
