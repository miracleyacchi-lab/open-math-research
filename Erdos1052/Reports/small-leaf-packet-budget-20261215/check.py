from fractions import Fraction as F
from math import prod,isqrt,log,ceil
from itertools import product
from functools import lru_cache
@lru_cache(None)
def fac(n):
    d=2;out={}
    while d*d<=n:
        while n%d==0:out[d]=out.get(d,0)+1;n//=d
        d=3 if d==2 else d+2
    if n>1:out[n]=out.get(n,0)+1
    return out
def tree(p):
    todo=[p];seen={p};rows={}
    while todo:
        z=todo.pop();f=fac(z+1);C=tuple(q for q in f if q not in (2,5))
        if any(f[q]!=1 or q in seen for q in C):return None
        seen.update(C);todo.extend(C);rows[z]=(f[2],f.get(5,0),C)
    if prod(F(z+1,z) for z in rows)>=2:return None
    return rows
nt=0
for p in range(3,10001,2):
    if p==5 or fac(p)!={p:1}:continue
    R=tree(p)
    if R is None:continue
    leaves=[z for z,(h,w,C) in R.items() if not C]
    assert leaves and len(set((R[z][0],R[z][1]) for z in leaves))==len(leaves)
    F0=prod(F(z+1,z) for z in R)
    assert F0-1 <4*sum(F(1,z-1) for z in leaves)
    P=min(leaves)
    # exact square-root comparison: (F-1)^2 * P < 48^2.
    assert (F0-1)**2*P<48**2
    nt+=1
print('source-blind exact smooth-leaf tail controls:',nt)
# exact high-dyadic Möbius normalizations and sign/tail checks
def divs(f):
    out=[1]
    for q,j in f.items():out=[v*q**k for v in out for k in range(j+1)]
    return out
nc=0
for b in (4,8,16):
    for d in (3,5,7,9,15,21,25,27,33,35,45,49,65,77,105,121,165,225):
        f=fac(d);c=d//prod(f);Z=divs({q:1 for q in f})
        P=prod((1+F(1,2**(b*c*z)))**((-1)**(len(f)-len(fac(z)))) for z in Z)
        x=F(1,2**(b*c))
        if len(f)%2==0:assert 1<P<2 and P-1<4*x
        if c==1:
            g0=(1+F(1,2**b))**((-1)**len(f))
            Q=min(f)
            assert abs(P/g0-1)<4*F(1,2**(b*Q))
        nc+=1
print('exact high-dyadic normalization controls:',nc)
# exact combinatorial count, including deficient-even-radical cases.
cnt=0
for r in range(1,6):
    for j in product(range(1,5),repeat=r):
        primes=(3,5,7,11,13)[:r]
        ds=divs(dict(zip(primes,j)));T=len(ds)
        Te=sum(len(fac(d))%2==0 for d in ds)
        assert 2*Te==T+prod(1-v for v in j)
        if r>=2:assert (2*Te)**3>=T*T
        for K in (2,4,8,14):
            s=sum(q<K for q in primes)
            A=[d for d in ds if d>1 and d//prod(fac(d))>=K]
            Ae=[d for d in A if len(fac(d))%2==0]
            B=[d for d in ds if d>1 and all(v==1 and q>=K for q,v in fac(d).items())]
            assert len(B)==2**(r-s)-1 and not set(A)&set(B)
            N=len(Ae)+len(B)
            assert Te<=len(Ae)+(K-1)*2**r
            if r>=2:
                pcount=sum(len(fac(q))==1 and fac(q).get(q)==1 for q in range(2,K))
                assert T*T<=(4*K*(N+1)*2**pcount)**3
            cnt+=1
print('exact divisor count controls:',cnt)
# constant arithmetic (not numerical verification of Matveev).
C0=10**12;C=10**13
assert (F(7,5)*30**6*141*2)<C0
assert (F(7,5)*30**6*141*12)<C
assert 144*(100200**2)<2*10**12
assert 144*(1000*C0**2)**2<2*10**12*C**4
print('PASS coefficient constants and all arithmetic replays')
# Check the new two-normalization identities on actual admissible local packets.
np=0;pur=0
for beta,lim in ((2,35),(5,17)):
    seen=set()
    for E in range(1,lim+1):
        b=E&-E
        for q,j in fac(E//b).items():
            for k in range(1,j+1):
                M=b*q**k;m=M//q
                if (M,m) in seen:continue
                seen.add((M,m))
                Q=(beta**M+1)//(beta**m+1);f=fac(Q)
                roots=[p for p in f if p not in (2,5)]
                if not roots or any(f[p]!=1 or pow(beta,m,p)==p-1 for p in roots):continue
                used={}
                for p in roots:
                    R=tree(p)
                    if R is None or used.keys()&R.keys():break
                    used.update(R)
                else:
                    FF=prod(F(p+1,p) for p in used)
                    if FF>=2:continue
                    H=f.get(2,0)+sum(h for h,w,C in used.values())
                    W=f.get(5,0)+sum(w for h,w,C in used.values())
                    assert Q*FF==2**H*5**W
                    S0=F(Q,beta**(M-m))*FF
                    S1=(1+F(1,beta**M))*FF
                    assert S0==F(2**H*5**W,beta**(M-m))
                    assert S1==F((beta**m+1)*2**H*5**W,beta**M)>1
                    assert abs(S0-1)<=FF-1+F(1,beta**m)
                    assert S1-1<=FF-1+F(2,beta**M)
                    if S0==1:
                        assert beta==2 and W==0 and M<=7
                        pur+=1
                    np+=1
print('exact two-normalization local packets:',np,'unit pure exceptions:',pur)
print('PASS all additional packet identities')
