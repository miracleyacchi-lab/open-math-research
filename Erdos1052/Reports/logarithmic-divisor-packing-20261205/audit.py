"""Exact finite regressions for the all-divisor grouping and leaf-count argument.
These tests do not certify Matveev's theorem or prove an absolute H2 bound.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import prod, isqrt
import json

def fac(n):
    out=[];q=2
    while q*q<=n:
        j=0
        while n%q==0:n//=q;j+=1
        if j:out.append((q,j))
        q+=1
    if n>1:out.append((n,1))
    return out

def divs(n):
    return sorted(prod(q**i for (q,j),i in zip(fac(n),I)) for I in product(*(range(j+1) for q,j in fac(n))))

@lru_cache(None)
def packet(base,m,d):
    den=prod(packet(base,m,z) for z in divs(d) if z<d)
    v=base**(m*d)+1
    assert v%den==0
    return v//den

counts=dict(partitions=0,groups=0,parity_pairs=0,positive_leading=0,normalizations=0,tail_inequalities=0,small_divisor_cuts=0,tau_bounds=0,charge_controls=0)
for u in range(1,202,2):
    f=fac(u);all_ds=divs(u)
    for d0 in all_ds:
        j0=dict(fac(d0))
        axes=[[(tuple(range(j0.get(q,0)+1)),q**j0.get(q,0),1)]+[((i,),q**(i-1),q) for i in range(j0.get(q,0)+1,j+1)] for q,j in f]
        cells=list(product(*axes))
        ds_seen=[]
        assert len(cells)==prod(j-j0.get(q,0)+1 for q,j in f)
        for cell in cells:
            ds=[prod(q**i for (q,j),i in zip(f,exps)) for exps in product(*(c[0] for c in cell))]
            assert len(ds)<=len(divs(d0));ds_seen+=ds
            A=prod(c[1] for c in cell);R=prod(c[2] for c in cell)
            assert A%d0==0
            for b in (1,2,8):
                for beta in (2,5):
                    lhs=prod(packet(beta,b,d) for d in ds)
                    rhs=packet(beta,b*A,R)
                    assert lhs==rhs
                    if b*A>=7:
                        x=F(1,beta**(b*A));D=b*A*prod(q-1 for q,j in fac(R));f0=F(rhs,beta**D)
                        assert abs(f0-1)<2*x
                        assert (f0>1)==(len(fac(R))%2==0)
                        counts['normalizations']+=1
                        if len(fac(R))%2==0:counts['positive_leading']+=1
                    counts['groups']+=1
        assert sorted(ds_seen)==all_ds
        for k,(q,j) in enumerate(f):
            L=j-j0.get(q,0)
            if L==0:continue
            others=[i for i in range(len(f)) if i!=k]
            for rest in product(*(axes[i] for i in others)):
                r=prod(c[2] for c in rest);a=prod(c[1] for c in rest)
                c0,c1=axes[k][:2]
                assert c0[1]==c1[1] and c0[2]==1 and c1[2]==q
                assert (len(fac(r))%2)!=(len(fac(r*q))%2)
                counts['parity_pairs']+=1
        counts['partitions']+=1
    for M in range(4,50):
        if u<M:continue
        big=[q for q,j in f if q>=M]
        if big:d0=big[0];assert len(divs(d0))==2
        else:
            d0=1
            for q,j in f:
                for _ in range(j):
                    if d0<M:d0*=q
            assert M<=d0<M*M and u%d0==0
        assert len(divs(d0))**2 <= 25**10*M
        counts['small_divisor_cuts']+=1
for M in range(4,1001):
    g=F(16,2**M);n=2*M
    s=F(5*(n+1),2*2**n)
    assert s<g/4 and s<1
    assert s/(1-s)<g/2
    assert F(7,8)/(1+g/8)>F(1,2)
    assert (1+F(2,2**max(M,7)))*F(313,160)<2
    counts['tail_inequalities']+=1
for n in range(1,10001):
    # explicit elementary divisor bound tau(n) <= 25^5 n^(1/4) for odd n
    if n%2:
        assert len(divs(n))**4 <= 25**20*n
        counts['tau_bounds']+=1
# Direct finite algebraic controls for the normalization and two-base coefficient bounds.
for W in range(1,51):
    for z in range(-2,3*W+5):
        for beta,gamma in ((2,5),(5,2)):
            T=F(gamma**W,beta**z) if z>=0 else F(gamma**W*beta**(-z))
            if F(1,2)<T<3:
                assert T!=1 and z>=0
                assert z<= (3*W if beta==2 else W)
                counts['charge_controls']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
