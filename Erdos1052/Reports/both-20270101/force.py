from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
def prime(n):
    return n>3 and all(n%i for i in range(3,isqrt(n)+1,2))
def force(d,ban,L):
    @lru_cache(None)
    def cost(p):
        if p>=2000:return F(2,p-1)
        K=min(2*p,200)
        best=F(2,K*p-2)
        for k in range(2,K,2):
            m=k
            while m%2==0:m//=2
            j=0
            while m%3==0:m//=3;j+=1
            r=k*p-1
            if m==1 and r not in ban and prime(r):
                best=max(best,cost(r)-L*j)
        return F(1,p)-F(1,2*p*p)+F(1,3*p**3)+best
    upper=d*L+F(1,2**97)+F(6,2**16)
    for j in range(d+1):
        for i in range(1,17):
            p=2**i*3**j-1
            if p>10000 and j*L>=F(2,p-1):continue
            if p not in ban and prime(p):upper+=max(0,cost(p)-j*L)
    n=3**d
    a=1<<(n.bit_length()-1)
    z=F(n-a,n+a)
    lower=sum(2*z**i/i for i in range(1,12,2))
    return int(upper*10**6)+1,int(lower*10**6)
for e,d,B,tests in [(5,5,[31,61],[(5,95),(7,300)]),(7,5,[23,137,547],[(5,90),(7,95)]),(11,8,[7,17,67,83,331,661],[(5,60),(11,65)]),(13,9,[5,7,13,17,19,103],[(11,40)]),(19,14,[5,7,11,13,23,31],[(17,10)])]:
    for p,l in tests:
        a,b=force(d,B+[p],F(l,10000))
        assert a<b
        print(e,p,l,a,b)
