#!/usr/bin/env python3
"""Exact arithmetic controls for squarefree five-source order budgets."""
from math import gcd, isqrt, prod, comb, lcm
from itertools import combinations
from fractions import Fraction as F
from random import Random
import json


def fac(n):
    out={};p=2
    while p*p<=n:
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:out[n]=1
    return out

# Exact recursive cyclotomic products, retaining the base 6.
C={1:6};controls=0;maxratio=F(0)
for d in range(7,1502,2):
    if gcd(d,15)!=1:continue
    f=fac(d);Q=5**d+1;D=prod(C[x] for x in C if d%x==0)
    assert Q%D==0;Q//=D;C[d]=Q
    if any(m!=1 for m in f.values()):continue
    N=prod(p-1 for p in f);mu=(-1)**len(f);qmin=min(f)
    rho=F(5,6)**mu*F(Q,5**N)
    assert Q>1 and gcd(Q,30)==1
    ratio=abs(rho-1)*5**qmin
    assert 0<ratio<F(5,2) and 0<rho<2
    maxratio=max(maxratio,ratio);controls+=1

# Uniform prime-count bound: numerical controls only; proof is dyadic
# central binomial divisibility and theta_2(x)<4x.
B0=50000
s=bytearray(b'\1')*(B0+1);s[:2]=b'\0\0'
for p in range(2,isqrt(B0)+1):
    if s[p]:s[p*p:B0+1:p]=b'\0'*((B0-p*p)//p+1)
primes=[p for p in range(2,B0+1) if s[p]]
pi=0;picontrols=0
for n in range(1,B0+1):
    pi+=s[n]
    if n>=16:
        assert pi*(n.bit_length()-1)<=9*n;picontrols+=1

# Test the exact order-union counting identity at reduced artificial T.
# These are not actual H2 packets; the real theorem has T=2^44(...).
def order(b,q):
    o=q-1
    for p in fac(o):
        while o%p==0 and pow(b,o//p,q)==1:o//=p
    assert pow(b,o,q)==1
    return o
rng=Random(1052);subsets=0;smallorder=0;cases=0;union_sizes=[]
orders={q:(order(2,q),order(5,q)) for q in primes if 7<=q<=3000 and q!=5}
for T in (8,12,16,20,24,32,48,64,96):
    pool=[q for q in orders if q>T];low=[q for q in pool if min(orders[q])<T]
    for it in range(4):
        A=sorted(set(rng.sample(low,min(6,len(low))))|set(rng.sample(pool,6)))
        g=T.bit_length()-1;v=3*T//g
        for t in range(1,min(4,len(A))+1):
            eligible=set()
            for ds in combinations(A,t):
                a,b=(lcm(*(orders[q][i] for q in ds)) for i in (0,1))
                subsets+=1
                if min(a,b)<T:
                    beta,i=(2,a) if a<T else (5,b)
                    assert pow(beta,i,prod(ds))==1
                    eligible.add(ds);smallorder+=1
            union=set()
            for beta in (2,5):
                for i in range(1,T):
                    S=[q for q in A if pow(beta,i,q)==1]
                    assert len(S)<=v
                    union.update(combinations(S,t))
            assert union==eligible
            assert len(union)<=2*T*comb(v,t) if v>=t else not union
            cases+=1
            union_sizes.append([T,it,t,len(A),len(union)])

# Verify the exact binomial comparison used for arbitrary t,v,r.
comparisons=0
for t in range(1,41):
    for v in range(0,81,2):
        r=2*max(t,v)+rng.randrange(0,8)
        assert comb(r,t)>=2**t
        assert (comb(v,t) if v>=t else 0)*2**t<=comb(r,t)
        comparisons+=1

# Explicit parameters for the polynomial M5 budget.
def params(n,c,B):
    m=n.bit_length();t=2*(64+m+(c+1).bit_length()+(B+1).bit_length())
    T=2**44*(1+t*B*m);g=T.bit_length()-1;v=3*T//g
    N=9*T//g+2*max(v,t)-1
    D=130+2*(c+1).bit_length()+2*(B+1).bit_length()
    R=9*2**44*(1+D*B)
    assert 2**t>4*T and 2**(t-1)>c*n
    assert t<=D*m and T<=2**44*(1+D*B)*m*m
    assert N<=R*m*m
    return m,t,T,g,v,N,R

paramcontrols=0
for n in (2,3,16,1000,10**100,10**10000):
    for c in (1,2,5,10,100):
        for B in (1,2,5):params(n,c,B);paramcontrols+=1

def cap(D,p,b):
    # delta=1-p/b; j0>=8/delta ensures growth of 2^(delta*j)/(j+1)^4.
    j=(8*b+(b-p)-1)//(b-p)
    def good(j):return 2**((b-p)*j)>(2*D*(j+1)**4)**b
    while not good(j):j+=1
    assert good(j)
    if j>(8*b+(b-p)-1)//(b-p):assert not good(j-1)
    for i in range(j,j+20):assert good(i)
    return j

caps=[]
for c in (1,2,5,10,100):
    R=params(2,c,1)[-1];D=(92*c+6)*R+94+2*(c+3).bit_length()
    for p,b in ((0,1),(1,2),(3,4),(9,10),(99,100)):
        caps.append(dict(kind='smooth',c=c,p=p,b=b,D=D,j0=cap(D,p,b)))
    for B in (1,2,5):
        R=params(2,c,B)[-1]
        for u in (1,2,10):
            D=(2*u+92*c)*B*R+94+2*(c+3).bit_length()
            caps.append(dict(kind='bounded_u',c=c,B=B,u=u,D=D,j0=cap(D,0,1)))

# Sharpen the conservative caps by covering whole dyadic intervals of n.
# All j>=j0 are already excluded by the analytic power-vs-polynomial bound.
interval_controls=0
for z in caps:
    c=z['c'];last=0
    for j in range(1,z['j0']):
        B=z.get('B',1);m,t,T,g,v,N,R=params(2**j,c,B)
        tail=2*(45+(c+3).bit_length()+2*m)+2*c*N*B*m*(45+m)
        if z['kind']=='smooth':
            p,b=z['p'],z['b'];ymax=2**((p*(j+1)+b-1)//b)
            rhs=6*N*ymax+tail
        else:rhs=2*z['u']*N*B*m+tail
        if 2**j-1<=rhs:last=j
        interval_controls+=1
    z['j_refined']=last+1
    assert 1<=z['j_refined']<=z['j0']

# Exact safe constant comparison in the inherited Matveev specialization.
assert 2*(14*30**6*3**5*2//10)<2*10**12
for l in range(1,5001):
    assert 4*10**12*(l+3)+2*(l+3)+1<2**44*(1+l)

print(json.dumps(dict(normalizer_controls=controls,maxratio=str(maxratio),
    prime_count_controls=picontrols,union_cases=cases,subset_controls=subsets,
    low_order_subsets=smallorder,union_sizes=union_sizes,binomial_controls=comparisons,
    parameter_controls=paramcontrols,matveev_constant_controls=5000,
    cap_endpoint_controls=20*len(caps),interval_controls=interval_controls,caps=caps),indent=2,sort_keys=True))
