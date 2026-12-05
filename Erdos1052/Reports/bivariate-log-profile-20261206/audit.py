from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod
from random import Random
import json
import sympy as sp

@lru_cache(None)
def tree(p):
    fac=sp.factorint(p+1);h=int(fac.pop(2,0));w=int(fac.pop(5,0))
    if any(e!=1 for e in fac.values()):raise ValueError('ordinary multiplicity')
    return p,h,w,tuple(tree(int(c)) for c in sorted(fac))

def nodes(t):
    yield t
    for c in t[3]:yield from nodes(c)

def labels(ts):return [v[0] for t in ts for v in nodes(t)]
def abundance(ts):return prod((Q(p+1,p) for p in labels(ts)),start=Q(1))
def admissible(ts):
    ps=labels(ts);return len(ps)==len(set(ps)) and abundance(ts)<2

@lru_cache(None)
def hw(t):
    return t[1]+sum(hw(c)[0] for c in t[3]),t[2]+sum(hw(c)[1] for c in t[3])

def pmul(A,B):
    C={}
    for (a,b),x in A.items():
        for (c,d),y in B.items():
            k=a+c,b+d;C[k]=C.get(k,0)+x*y
    return {k:v for k,v in C.items() if v}

@lru_cache(None)
def poly(t):
    A={(0,0):1}
    for c in t[3]:A=pmul(A,poly(c))
    k=hw(t);A[k]=A.get(k,0)-1
    return {k:v for k,v in A.items() if v}

def forest_poly(ts):
    A={(0,0):1}
    for t in ts:A=pmul(A,poly(t))
    return A

def scalar(A):
    c=[Q(0)]*(max(a+b for a,b in A)+1)
    for (a,b),v in A.items():c[a+b]+=Q(v,2**a*5**b)
    return c

def ev(c,t):
    y=Q(0)
    for a in reversed(c):y=y*t+a
    return y

def trunc(A,T):return {k:v for k,v in A.items() if sum(k)<T}

def small_forest(ts,T):
    def descend(t):
        if sum(hw(t))<T:yield t
        else:
            for c in t[3]:yield from descend(c)
    return tuple(v for t in ts for v in descend(t))

def norm(c,r):return sum((abs(v)*r**i for i,v in enumerate(c)),Q(0))

def inverse_and_log(c,N):
    assert c[0]==1
    a=[Q(1)]
    for j in range(1,N+1):a.append(-sum((c[i]*a[j-i] for i in range(1,min(j,len(c)-1)+1)),Q(0)))
    ell=[Q(0)]
    for j in range(1,N+1):ell.append(-sum((i*c[i]*a[j-i] for i in range(1,min(j,len(c)-1)+1)),Q(0))/j)
    return a,ell

@lru_cache(None)
def cuts(t):
    h,w=hw(t)
    out=[(h,w,-1)]
    for choices in product(*(cuts(c) for c in t[3])):
        out.append((sum(a for a,b,s in choices),sum(b for a,b,s in choices),prod(s for a,b,s in choices)))
    return tuple(out)

def expand_cuts(ts):
    A={}
    for choices in product(*(cuts(t) for t in ts)):
        k=(sum(a for a,b,s in choices),sum(b for a,b,s in choices));A[k]=A.get(k,0)+prod(s for a,b,s in choices)
    return {k:v for k,v in A.items() if v}

def convolution(a,b,N):
    out=[Q(0)]*(N+1)
    for i,x in enumerate(a[:N+1]):
        for j,y in enumerate(b[:N+1-i]):out[i+j]+=x*y
    return out

def power(c,k,N):
    if k<0:c=inverse_and_log(c,N)[0];k=-k
    out=[Q(1)]+[Q(0)]*N
    for _ in range(k):out=convolution(out,c,N)
    return out

r=Q(8193,8192);r0=Q(6,5);r1=Q(3,2)
C=dict(trees=0,forests=0,antichain_checks=0,cutoff_checks=0,weighted_checks=0,radius_checks=0,positive_inverse_checks=0,positive_log_checks=0,log_partial_checks=0,log_relation_checks=0,known_E=0,source_normalization_checks=0,profile_pair_checks=0,distinct_profile_checks=0)
fixtures=[]
for p0 in sp.primerange(3,1800):
    p=int(p0)
    if p==5:continue
    try:t=tree(p)
    except ValueError:continue
    if admissible((t,)):
        fixtures.append((t,));C['trees']+=1
rng=Random(105220261206)
trees=[t[0] for t in fixtures]
for _ in range(300):
    ts=tuple(rng.sample(trees,rng.randint(2,4)))
    if admissible(ts) and len(labels(ts))<=18:fixtures.append(ts)
fixtures=list(dict.fromkeys(fixtures))

cache=[]
for ts in fixtures:
    A=forest_poly(ts);c=scalar(A);assert ev(c,1)==1/abundance(ts)
    assert A==expand_cuts(ts);C['antichain_checks']+=1
    C['forests']+=1
    for T in (1,2,3,5,8,13,21,34):
        assert trunc(A,T)==trunc(forest_poly(small_forest(ts,T)),T);C['cutoff_checks']+=1
    for scale in (Q(1),r,r0,r1):
        x=scale/2;y=scale/5
        vs=[v for t in ts for v in nodes(t)]
        weights=[x**h*y**w for h,w in map(hw,vs)]
        assert sum(weights,Q(0))<=x/((1-x)**2*(1-y))
        assert norm(c,scale)<=prod((1+w for w in weights),start=Q(1))
        C['weighted_checks']+=1
    assert ev(c,r)>Q(1,4);C['radius_checks']+=1
    a,l=inverse_and_log(c,24)
    assert min(a)>=0 and convolution(c,a,24)==[Q(1)]+[Q(0)]*24;C['positive_inverse_checks']+=25
    assert min(l)>=0;C['positive_log_checks']+=24
    # ln4<3/2. This is a finite coefficient check of the proven analytic norm.
    assert sum((v*r**i for i,v in enumerate(l)),Q(0))<Q(3,2);C['log_partial_checks']+=1
    cache.append((ts,c,l))

for _ in range(180):
    chosen=rng.sample(cache,3);ks=[rng.randint(-2,2) for _ in chosen];N=8
    c=[Q(1)]+[Q(0)]*N
    for (_,p,l),k in zip(chosen,ks):c=convolution(c,power(p,k,N),N)
    log=[sum((k*l[j] for (_,p,l),k in zip(chosen,ks)),Q(0)) for j in range(N+1)]
    assert inverse_and_log(c,N)[1]==log
    for T in range(1,N+2):assert all(x==0 for x in c[1:T])==all(x==0 for x in log[1:T]);C['log_relation_checks']+=1

# Exact E controls outside H2. Source normalization and pair comparison.
def source(b,n):
    fac=sp.factorint(b**n+1);fac.pop(7-b,0)
    assert all(e==1 for e in fac.values())
    return tuple(tree(int(p)) for p in sorted(fac))
known=[]
for a,e,N in [(2,1,60),(6,1,87360),(18,4,146361946186458562560000)]:
    S2,S5=source(2,a),source(5,e)
    ps=labels(S2)+labels(S5);assert len(ps)==len(set(ps)) and 2**a*5**e*prod(ps)==N
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in ps)==2*N
    X=e-sum(v[2] for t in S5 for v in nodes(t));Y=sum(v[1] for t in S5 for v in nodes(t))
    assert 2**Y<5**X<2**(Y+1)
    for S,b,n,V in [(S2,2,a,Q(2**Y,5**X)),(S5,5,e,Q(5**X,2**(Y+1)))]:
        c=scalar(forest_poly(S));assert ev(c,1)==V*(1+Q(1,b**n));known.append((b,n,X,Y,V,S,c));C['source_normalization_checks']+=1
    C['known_E']+=1
for i,first in enumerate(known):
    for second in known[i+1:]:
        b,n,X,Y,V,S,c=first;bb,nn,XX,YY,VV,SS,cc=second
        assert (ev(c,1)==ev(cc,1))==(set(labels(S))==set(labels(SS)))
        C['distinct_profile_checks']+=1
        for T in range(1,min(n,nn)+1):
            if (c+[0]*T)[:T]!=(cc+[0]*T)[:T]:continue
            tail=norm([0]*T+c[T:],1)+norm([0]*T+cc[T:],1)
            assert abs(V-VV)<=tail+Q(1,b**n)+Q(1,bb**nn)
            assert tail<=r1**(-T)*(norm(c,r1)+norm(cc,r1))
            C['profile_pair_checks']+=1
print(json.dumps(C,indent=2,sort_keys=True))
