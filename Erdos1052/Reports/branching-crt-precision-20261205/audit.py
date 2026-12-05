from functools import lru_cache
from math import gcd,prod
from random import Random
import json
import sympy as sp

# t=(p, smooth multiplier, children), complete ordinary prime trees.
@lru_cache(None)
def tree(p):
    f=sp.factorint(p+1)
    m=2**f.pop(2,0)*5**f.pop(5,0)
    if any(e!=1 for e in f.values()): raise ValueError('repeated ordinary factor')
    return (p,m,tuple(tree(int(c)) for c in sorted(f)))

def nodes(t):
    yield t
    for c in t[2]: yield from nodes(c)
@lru_cache(None)
def size(t): return 1+sum(size(c) for c in t[2])

def weights(t,a=1):
    p,m,ch=t
    yield p,a
    for c in ch: yield from weights(c,a*((p+1)//c[0]))

def signed_repr(t,r):
    p,m,ch=t
    assert 0<=r<p
    if not ch:
        return {p:r},r
    r0=r%m; a=r-r0
    digs={}; B=0
    for c in ch:
        pc=c[0]; coef=(p+1)//pc
        rc=(a*pow(coef,-1,pc))%pc
        d,sc=signed_repr(c,rc)
        assert 0<=sc<size(c)*pc and sc%pc==rc
        digs.update(d); B+=coef*sc
    assert (B+r0-r)%(p+1)==0
    carry=(B+r0-r)//(p+1)
    assert 0<=carry<=size(t)-1
    digs[p]=r0-carry
    S=B+digs[p]
    assert 0<=S<size(t)*p and S%p==r
    return digs,S

def caps(t):
    return {p:(p-1 if not ch else m+size(u)-2) for u in nodes(t) for p,m,ch in (u,)}

def nonnegative_repr(t,r,offsets=None):
    w=dict(weights(t)); sh={u[0]:size(u)-1 for u in nodes(t)}
    if offsets is None: offsets={p:0 for p in w}
    target=(r-sum(w[p]*(sh[p]+offsets[p]) for p in w))%t[0]
    d,_=signed_repr(t,target)
    k={p:d[p]+sh[p]+offsets[p] for p in w}
    for p,cap in caps(t).items():assert offsets[p]<=k[p]<=offsets[p]+cap
    assert sum(w[p]*k[p] for p in w)%t[0]==r%t[0]
    return k

@lru_cache(None)
def path_cost(t):
    p,m,ch=t
    if not ch:return p
    return min(max((p+1)//c[0],path_cost(c)) for c in ch)

def branch_cost(t):return 1+max(caps(t).values())

def ev(t,k,z,mod):
    p,m,ch=t
    return (m*prod(ev(c,k,z,mod) for c in ch)-pow(z,k[p],mod))%mod

def liftroot(beta,n,q,p,t):
    a=1
    for j in range(1,t):
        mod=p**(j+1);f=(pow(a,q,mod)+pow(beta,n,mod))%mod
        assert f%p**j==0
        a += (-f//p**j*pow(q*pow(a,q-1,p),-1,p)%p)*p**j
    assert (pow(a,q,p**t)+pow(beta,n,p**t))%p**t==0
    return a

def liftmarks(t,beta,n,q,precision):
    p=t[0];a=liftroot(beta,n,q,p,precision)
    k={v[0]:0 for v in nodes(t)}
    for j in range(1,precision):
        mod=p**(j+1);v=ev(t,k,a,mod);assert v%p**j==0
        c=((pow(a,p**(j-1),mod)-1)//p**j)%p
        assert c
        d=nonnegative_repr(t,(v//p**j)*pow(c,-1,p)%p)
        for r in k:k[r]+=p**(j-1)*d[r]
        assert ev(t,k,a,mod)==0
    lim=(p**(precision-1)-1)//(p-1)
    for r,b in caps(t).items():assert 0<=k[r]<=b*lim
    return k

z=sp.Symbol('z')
def poly(t,k):
    p,m,ch=t;u=sp.Poly(m,z)
    for c in ch:u*=poly(c,k)
    return u-sp.Poly(z**k[p],z)

C=dict(local_trees=0,branching_trees=0,all_residue_checks=0,offset_residue_checks=0,strict_cost_improvements=0,source_profiles=0,precision_2=0,precision_3=0,precision_4=0,exact_resultants=0,source_square_skips=0)
examples=[];rng=Random(1052)
for p0 in sp.primerange(3,2500):
    p=int(p0)
    if p==5:continue
    try:t=tree(p)
    except ValueError:continue
    ns=list(nodes(t));ps=[v[0] for v in ns]
    if len(set(ps))!=len(ps) or prod(v+1 for v in ps)>=2*prod(ps):continue
    C['local_trees']+=1
    C['branching_trees']+=int(any(len(v[2])>=2 for v in ns))
    for r in range(p):
        nonnegative_repr(t,r);C['all_residue_checks']+=1
    for _ in range(5):
        nonnegative_repr(t,rng.randrange(p),{r:rng.randrange(20) for r in ps});C['offset_residue_checks']+=1
    pc=path_cost(t);bc=branch_cost(t)
    if bc<pc:
        C['strict_cost_improvements']+=1
        if len(examples)<12:examples.append(dict(p=p,vertices=len(ns),branch_cost=bc,path_cost=pc,tree=repr(t)))
    for beta in (2,5):
        if beta==p:continue
        o=int(sp.n_order(beta,p))
        if o%2:continue
        n=o//2
        if pow(beta,n,p*p)==p*p-1:C['source_square_skips']+=1;continue
        q=bc
        while gcd(q,n*p)!=1:q+=1
        C['source_profiles']+=1
        for precision in (2,3,4):
            k=liftmarks(t,beta,n,q,precision)
            C['precision_'+str(precision)]+=1
            if precision==2 and q<=32:
                P=poly(t,k);T=sp.Poly(z**q+beta**n,z)
                assert P.eval(1)==p and k[p]<q
                R=int(sp.resultant(T,P));assert R and R%p**2==0
                C['exact_resultants']+=1
print(json.dumps(dict(counts=C,examples=examples),sort_keys=True,indent=2))
