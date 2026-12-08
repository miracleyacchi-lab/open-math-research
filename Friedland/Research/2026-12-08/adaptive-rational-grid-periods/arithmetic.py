from math import gcd
from random import Random

def ceil(a,b):return (a+b-1)//b

def partition(b,d,P):
    z=P+(b-P)%d
    return [z]+[d]*((b-z)//d)

rng=Random(8001); checks=0; gates=0
for _ in range(20000):
    n=rng.randrange(2,65);u=rng.randrange(1,n)
    if gcd(u,n)!=1:continue
    h=n-u;P=ceil(n,min(u,h))
    d=rng.randrange(P,3*n+P);e=rng.randrange(P,3*n+P)
    # Force integer cross-cell products while permitting arbitrary residue.
    e*=n//gcd(n,d*e)
    p0=P+rng.randrange(d);q0=P+rng.randrange(e)
    if d*q0%n or e*p0%n:continue
    B=rng.randrange(0,2*h+1);C=rng.randrange(0,2*h+1)
    b=p0+B*d;c=q0+C*e
    pb=partition(b,d,P);pc=partition(c,e,P)
    s=lambda p,q:ceil(u*p*q,n)
    assert sum(s(p,q) for p in pb for q in pc)==s(b,c)
    for p in set(pb):
        for q in set(pc):
            for w,z in [(e,p),(d,q)]:
                T=h//gcd(h,w);L=T*w;D=u*L//h;k=T*s(z,w)
                assert u*L%h==0 and n*k==h*z*D
                assert k>=D and s(p,q)>=max(p,q)
                assert n*s(p,q)>=u*p*q
                gates+=1
    Lb=d*h//gcd(d,h);Lc=e*h//gcd(e,h)
    a=lambda b,c:u*(b+c-2)//h
    assert a(b+Lb,c+Lc)==a(b,c)+u*(Lb+Lc)//h
    for width,regular,L,parts in [(b,d,Lb,pb),(c,e,Lc,pc)]:
        for x in set(parts):
            z=P+(width-P)%L
            if x not in partition(z,regular,P):z+=L
            assert z<=width and x in partition(z,regular,P)
            assert z<=P+L+regular-1
    checks+=1
print('ARITHMETIC cases',checks,'cell-growth gates',gates)
