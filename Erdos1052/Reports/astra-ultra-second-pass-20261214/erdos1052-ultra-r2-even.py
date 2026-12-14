"""Exhaustive period certificate; Python 3.9+, standard library; run without -O."""
from math import isqrt, gcd, prod
from itertools import product
def prime(p):
    return p>=2 and all(p%j for j in range(2,isqrt(p)+1))
def fac(n):
    i=2
    while i*i<=n:
        if n%i==0:
            yield i
            while n%i==0:n//=i
        i+=1
    if n>1: yield n
def order(a,n,p):
    assert pow(a,n,p)==1
    for q in fac(n):assert pow(a,n//q,p)!=1
PP=(11,1901,50150933101)
PS=(11,41,71,521,9161)
for p in set(PP+PS):
    assert prime(p)
    order(2,p-1 if p in PP else (p-1)//2,p)
for p,n in zip(PP,(5,50,50)):order(5,n,p)
for p,n in zip(PS,(5,20,5,10,20)): order(5,n,p)
print('prime and exact order checks passed')

def L(p,v):
    g=pow(2,(p-1)//5,p)
    return [pow(g,i,p)for i in range(5)].index(pow(v,(p-1)//5,p))
for odd in [False,True]:
    coeff=(3,2,1) if odd else (2,1,3)
    for i in range(20):
        x=pow(2,i,25)
        N=(x if x%2 else x+25) if odd else 4*x
        val=sum(c*L(p,1+pow(5,N,p)) for c,p in zip(coeff,PP))%5
        assert val==(x-i if odd else x+2)%5
print('40 simultaneous fifth-character identities passed')

def formula(p,b,r,A,B):
    z=625%p
    eps=-1 if b==2 and p in (41,9161) else 1
    g1=(1+eps*z)*pow(z,-3,p)%p
    g2=(1+eps*z*z)*pow(z,-6,p)%p
    return pow(z,3*A,p)*pow(g2*pow(g1,-1,p)%p,(-1)**(r+1)*2**(r-1)*B,p)%p
def survive(p,b,r,A,B):
    y=formula(p,b,r,A,B)
    return y==1 if p==11 else pow(1-y,(p-1)//2,p)!=1
def chi(t):
    return 1 if t%5 in (1,4) else -1
for b in [2,4]:
    S=[(r,A,B) for r in range(4,232) for A in range(1,5) for B in (-1,1)]
    cnt=[]
    for p in PS:
        assert pow(2,228,(p-1)//gcd(p-1,8))==1
        S=[v for v in S if survive(p,b,*v)]
        cnt.append(len(S))
        if p==71: assert all(A==3 and r%2 and B==(-1)**((r-1)//2) for r,A,B in S)
        if p==521: assert all(r%6==3 for r,A,B in S)
    assert cnt==[456,228,114,38,20 if b==2 else 12]
    print('b=',b, 'surviving counts',cnt, 'r mod 228',sorted(r%228 for r,A,B in S))
    num=0
    for r in range(4,11):
      for j in range(r+1):
        qs=[7]*j+[3]*(r-j)
        for t in [1,3,7,9]:
          w=(b*t*4)%5
          A=w*prod(q-1 for q in qs)%5
          B=chi(w)
          for p in PS:
            f=lambda v:(1+pow(5,b*t*v,p))%p
            for q in qs:
                old=f
                f=lambda v,f=old,q=q:f(q*v)*pow(f(v),-1,p)%p
            assert f(1)==formula(p,b,r,A,B)
            num+=1
    print('direct Mobius comparisons',num)

