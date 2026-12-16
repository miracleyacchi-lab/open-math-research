from math import gcd
from fractions import Fraction

def factors(n):
    a=[]; p=3
    while p*p<=n:
        while n%p==0: a.append(p); n//=p
        p+=2
    if n>1: a.append(n)
    return a

n1=n2=n3=n4=0
for m in range(2,13):
    for t in range(3,102,2):
        r=max(factors(t)); b=(1<<m)+1
        q=((1<<(m*r))+1)//b
        c=r if b%r==0 else 1
        assert q%c==0 and q>c
        A=q//c; whole=(1<<(m*t))+1
        assert whole%A==0 and gcd(A,whole//A)==1
        n1+=1
for G in [1,2,4,8,16]:
    for d in range(1,102,2):
        whole=(1<<(G*d))+1; m=G
        for r in reversed(factors(d)):
            b=(1<<m)+1; q=((1<<(m*r))+1)//b
            assert (b%r==0)==(((1<<G)+1)%r==0)
            c=r if b%r==0 else 1
            assert q%c==0
            A=q//c
            assert whole%A==0 and gcd(A,whole//A)==1
            m*=r; n2+=1
        assert m==G*d
for m in range(2,13):
    x=Fraction(1,1<<m)
    for r in range(3,(1<<m)+2,2):
        for k in range(m+3):
            y=Fraction(r,1<<k)
            if y>1-x: assert y>=1+x
            n3+=1
for u in range(2,9):
    Q=((1<<(3**u))+1)//3
    assert Q%(3**u)==0 and Q%(3**(u+1))!=0
    assert Q%19==0 and Q%(19**2)!=0
    n4+=1
print(n1,n2,n3,n4,'PASS')
