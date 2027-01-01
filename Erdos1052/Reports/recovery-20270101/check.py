from sympy import primerange,divisors,isprime
from math import prod
s,E=3407,450894672
X=10**7
P=[p for p in range(33,X,32) if pow(s,E,p)==p-1 and isprime(p)]
W=10**13
def up(x):return (W+x-1)//x
def logup(t):
    a,b=6*t*t-3*t+2,6*t**3
    return (a*W+b-1)//b
# count <= 12*16*d for each order 32d. integrate, log <= bit_length
tail=sum(min(192*d*up(X),up(X)+up(32*d)*((X+192*d*32*d)//X).bit_length()) for d in divisors(E//16))
print(P,tail)
# all prime bases below X outside R
Y=20000
base=up(2**22)+logup(9)+logup(19)+up(100198817)+up(s*s)+up(292979**2)+sum(logup(p) for p in P)+tail
target=sum(2*W//((2*j+1)*3**(2*j+1)) for j in range(20))
print(base,target)
C=[5,7,13,11,31,17,43]
# choices exact small exponent, or at least upper threshold, incl absent
cases=[]
for a in C:
    u=[a**i for i in range(1,6) if a**i%3==1 and (a**i+1)%19]
    cases.append(u[:2]+[-u[2] if len(u)>2 else -a**6])
pool=[p for p in primerange(5,Y) if p not in C+P+[s,19]]
from itertools import product
print(cases)
def test(N):
    best=0
    for T in product(*cases):
        Z=base+sum(logup(abs(t)) for t in T)
        B=[3,19]
        for a,t in zip(C,T):
            if t<0:continue
            b=25 if a==5 else 1
            for v in T:
                if v>0:
                    z=v+1
                    while z%a==0:
                        z//=a
                        b*=a
            if b>t: break
            if b==t:B.append(a)
        else:
            A=[up(Y)]*N
            for p in pool:
                v=p
                while v<Y and any((v+1)%l==0 for l in B):v*=p
                if v<Y:A.append(logup(v))
            total=Z+sum(sorted(A,reverse=True)[:N])
            if total>best:best=total;rec=(T,B)
    print(N,best,rec)
test(145)
