"""Independent finite checks for auxiliary prime witnesses and gap constants."""
from math import isqrt
from fractions import Fraction as F
import json

def primes_through(n):
    a=bytearray(b'\1')*(n+1);a[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if a[p]: a[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [i for i,x in enumerate(a) if x]

def fac(n):
    r={};d=2
    while d*d<=n:
        while n%d==0:r[d]=r.get(d,0)+1;n//=d
        d+=1
    if n>1:r[n]=r.get(n,0)+1
    return r

def order(g,p):
    d=p-1
    for r in fac(d):
        while d%r==0 and pow(g,d//r,p)==1:d//=r
    return d

pools={}; counts=dict(auxiliary_primes=0,legendre_factorizations=0,offset_bounds=0,target_congruences=0,small_quotients=0,thresholds=0,normalizations=0)
ps=primes_through(5000)
for q in (3,5):
    pool=[]
    for p in ps:
        if p in (2,q) or pow(q,(p-1)//2,p)!=p-1: continue
        d=order(q,p)
        if pow(2,d,p)!=1:continue # finite cyclic group: 2 belongs to <q>
        t=next(i for i in range(d) if pow(q,i,p)==2)
        assert d%2==0 and pow(q,d//2,p)==p-1
        pool.append([p,d,t]);counts['auxiliary_primes']+=1
        if len(pool)==20:break
    pools[str(q)]=pool
    for n in range(2,15,2):
        N=q**n-2
        a=fac(N)
        nonres=[p for p,v in a.items() if pow(q,(p-1)//2,p)==p-1 and v%2]
        assert len(nonres)%2==1
        for p in nonres:
            assert pow(q,n,p)==2 and order(q,p)%2==0
        counts['legendre_factorizations']+=1
    for p,d,t in pool:
        for L in (1,2,d,max(1,2*d-1),2*d,2*d+1,3*d+5):
            # independently count offsets via division algorithm
            quotient,remainder=divmod(L,d)
            hist=[quotient+(r<remainder)+(r==0) for r in range(d)]
            assert sum(hist)==L+1 and hist[0]*2*d>=L+1
            if L>=2*d: assert min(hist)*4*d>=L+1
            counts['offset_bounds']+=1
        for k in range(33):
            for c in range(5):
                i=(d//2-k*t-c)%d
                assert pow(2,k,p)*pow(q,c+i,p)%p==p-1
                counts['target_congruences']+=1
for beta,gamma in ((2,5),(5,2)):
    for m in range(1,16):
        for q in (3,5,7,11,13):
            N=m*q; D=N-m
            Q,r=divmod(beta**N+1,beta**m+1);assert not r and Q>1
            R=Q
            while R%gamma==0:R//=gamma
            assert R>1
            counts['small_quotients']+=1
            for W in range(15):
                for z in range(min(D,3*W+4)+1):
                    T=F(gamma**W,beta**z)
                    if not F(1,2)<T<2:continue
                    f=F(Q,beta**D);F0=T/f
                    if not 1<F0<2:continue
                    assert F0==F(beta**(D-z)*gamma**W,Q)
                    assert T*(1+F(1,beta**m))==F0*(1+F(1,beta**N))>1
                    counts['normalizations']+=1
for K in list(range(1,1001))+[2**i for i in range(250)]:
    l=(4*K+4).bit_length()
    for E in (0,2**60,2**100):
        M=2**50*(l+1)+E;B=4*K*M*M+4
        assert M-4>=2**32*(4*B).bit_length()
        R=2**42*(M+1)*((4*K+4+M).bit_length()+1)+4
        assert R>M
        counts['thresholds']+=1
print(json.dumps({'counts':counts,'pools':pools},sort_keys=True,indent=2))
