#!/usr/bin/env python3
"""Independent rational products, direct modular orbits and cap verification."""
from math import gcd, isqrt, prod, comb
from itertools import combinations, product
from fractions import Fraction as F
from random import Random
import json

a=json.load(open('audit.json'))

def factors(n):
    out=[]
    for q in range(2,isqrt(n)+1):
        if n%q:continue
        j=0
        while n%q==0:n//=q;j+=1
        out.append((q,j))
    if n>1:out.append((n,1))
    return out

# Direct Mobius rational product instead of recursive division.
count=0;mx=F(0)
for d in range(7,1502,2):
    if gcd(d,15)!=1:continue
    f=factors(d)
    if any(j!=1 for q,j in f):continue
    Q=F(1);qs=[q for q,j in f]
    for mask in product((0,1),repeat=len(qs)):
        f0=d//prod(q for q,b in zip(qs,mask) if b)
        Q*=F(5**f0+1)**((-1)**sum(mask))
    assert Q.denominator==1 and gcd(Q.numerator,30)==1
    phi=prod(q-1 for q in qs);mu=(-1)**len(qs)
    rho=Q*F(5,6)**mu/5**phi
    r=abs(rho-1)*5**min(qs)
    assert 0<r<F(5,2) and 0<rho<2
    mx=max(mx,r);count+=1
assert count==a['normalizer_controls'] and str(mx)==a['maxratio']

# Independent trial division and direct modular orbits, same seeded samples.
pr=[q for q in range(7,3001) if all(q%p for p in range(2,isqrt(q)+1))]
def orbit(b,q):
    x=b%q;i=1
    while x!=1:
        x=x*b%q;i+=1
        assert i<=q-1
    return i
orders={q:(orbit(2,q),orbit(5,q)) for q in pr}
rng=Random(1052);subsets=lowcount=0;rows=[]
for T in (8,12,16,20,24,32,48,64,96):
    pool=[q for q in orders if q>T];low=[q for q in pool if min(orders[q])<T]
    for it in range(4):
        A=sorted(set(rng.sample(low,min(6,len(low))))|set(rng.sample(pool,6)))
        for t in range(1,min(4,len(A))+1):
            # Compute gcd/product test directly on each subset rather than
            # using the lcm of the individual orders.
            z=0
            for ds in combinations(A,t):
                d=prod(ds);subsets+=1
                if any(pow(b,i,d)==1 for b in (2,5) for i in range(1,T)):
                    z+=1;lowcount+=1
            g=T.bit_length()-1;v=3*T//g
            assert z<=2*T*(comb(v,t) if t<=v else 0)
            rows.append([T,it,t,len(A),z])
assert rows==a['union_sizes'] and subsets==a['subset_controls'] and lowcount==a['low_order_subsets']

# Check each explicit cap using independent binomial-growth boundary search.
def bits(n):
    m=0
    while n:n//=2;m+=1
    return m

def R(c,B):
    D=130+2*bits(c+1)+2*bits(B+1)
    return 9*2**44*(1+D*B)

ends=intervals=0
for z in a['caps']:
    c=z['c'];kind=z['kind'];j=z['j0']
    if kind=='smooth':
        D=(92*c+6)*R(c,1)+94+2*bits(c+3)
        p,b=z['p'],z['b']
    else:
        D=(2*z['u']+92*c)*z['B']*R(c,z['B'])+94+2*bits(c+3)
        p,b=0,1
    assert D==z['D']
    start=-(-8*b//(b-p));assert j>=start
    def passed(k):return (2**(b-p))**k>(2*D)**b*(k+1)**(4*b)
    assert passed(j) and (j==start or not passed(j-1))
    for k in range(j,j+20):assert passed(k);ends+=1
    last=0
    for k in range(1,j):
        m=k+1;B=z.get('B',1)
        t=128+2*m+2*bits(c+1)+2*bits(B+1)
        T=(1+t*B*m)<<44;g=bits(T)-1
        nmax=9*T//g+2*max(3*T//g,t)-1
        rem=2*(45+bits(c+3)+2*m)+2*c*nmax*B*m*(45+m)
        if kind=='smooth':
            exp=-(-p*m//b);rhs=6*nmax*(1<<exp)+rem
        else:rhs=2*z['u']*nmax*B*m+rem
        if (1<<k)-1<=rhs:last=k
        intervals+=1
    assert z['j_refined']==last+1
assert intervals==a['interval_controls']
assert ends==a['cap_endpoint_controls']
print(json.dumps(dict(normalizer_controls=count,union_cases=len(rows),subset_controls=subsets,
    low_order_subsets=lowcount,cap_endpoint_controls=ends,interval_controls=intervals,all_shared_controls_match=True),sort_keys=True,indent=2))
