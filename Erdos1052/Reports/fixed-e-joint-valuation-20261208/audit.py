"""Exact arithmetic controls for the joint valuation / periodic suffix lemmas.
Finite controls, not a proof of general fixed-e finiteness or of H2.
"""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations
from fractions import Fraction
from random import Random
from math import prod
import json
import sympy as sp

rng=Random(105220261208)
c=Counter()

def val(n,p):
    assert n != 0
    n=abs(n);r=0
    while n%p==0:
        n//=p;r+=1
    return r

def vq(q,p):
    return val(q.numerator,p)-val(q.denominator,p)

def affine(word):
    A,B=1,0
    for h in word:
        A,B=(1<<h)*A,(1<<h)*B+1
    return A,B

def suffix(word,H):
    assert H>0
    # End at the phase immediately after word[-1].
    rem=H;i=len(word)-1;rev=[]
    while rem>word[i]:
        rev.append(word[i]);rem-=word[i];i=(i-1)%len(word)
    rev.append(rem)
    g=list(reversed(rev));shift=word[i]-rem
    rot=word[i:]+word[:i]
    return g,shift,rot

def exact(p,word,H,W):
    A,B=affine(word);D=(A-1)*p-B
    assert D>0
    mu=val(D,2)-H
    if mu<=0:
        return None
    assert p< (1<<H)*5**W
    g,shift,rot=suffix(word,H)
    G,C=affine(g);A1,B1=affine(rot)
    assert G==1<<H and A==A1 and 0<C<G
    assert (p+C)%G==0
    b=(p+C)//G
    assert b==(p+G-1)//G and 1<=b<=5**W
    assert (b%2==1)==(shift==0)
    assert p==G*b-C
    delta=(A-1)*b-(1<<shift)*B1
    assert D==G*delta and mu==val(delta,2)
    assert val(D,5)==val(delta,5)
    # f o full_suffix = full_suffix o rotated period.
    assert A*C+B==G*(1<<shift)*B1+C
    if W==0:
        assert b==1 and shift==0
        assert any(h>1 for h in rot)
        # f_rot(1)-1 is sum of (2^h-2)*suffix products.
        tail=0
        for h in reversed(rot):
            if h!=1: break
            tail+=1
        assert mu==tail+1
        assert delta==sum(((1<<h)-2)*(1<<sum(rot[i+1:])) for i,h in enumerate(rot))
    c['positive_mu_suffix_reconstructions']+=1
    if W==0:c['pure_seed_reconstructions']+=1
    if shift:c['split_initial_step_reconstructions']+=1
    return b,shift,rot,g,delta

# Construct the residue predicted by the periodic backward bit pattern and also
# test arbitrary p. These are synthetic arithmetic examples, not prime forests.
for _ in range(6000):
    word=[rng.randrange(1,13) for _ in range(rng.randrange(1,8))]
    H=rng.randrange(2,100);g,shift,rot=suffix(word,H)
    G,C=affine(g)
    W=rng.randrange(0,5)
    seeds=[b for b in range(1,5**W+1) if (b%2==1)==(shift==0)]
    if not seeds:continue
    b=rng.choice(seeds);p=G*b-C
    if p<3 or p%5==0:continue
    assert exact(p,word,H,W) is not None
    c['constructed_suffix_controls']+=1
    if W==0:c['constructed_pure_controls']+=1
for _ in range(5000):
    H=rng.randrange(2,45);W=rng.randrange(0,4)
    p=rng.randrange(3,(1<<H)*5**W)|1
    if p%5==0 or p>=(1<<H)*5**W:continue
    word=[rng.randrange(1,10) for _ in range(rng.randrange(1,6))]
    exact(p,word,H,W)
    c['arbitrary_label_controls']+=1

# Verify phase-permutation return, including shifted starting phases.
for _ in range(1500):
    word=[rng.randrange(1,10) for _ in range(rng.randrange(1,6))]
    H=rng.randrange(2,45);g,shift,rot=suffix(word,H)
    W=rng.randrange(1,4);G,C=affine(g)
    b=rng.choice([b for b in range(1,5**W+1) if (b%2==1)==(shift==0)])
    p=G*b-C
    if p<3 or p%5==0:continue
    exact(p,word,H,W)
    for q in (3,5,7,11,13,17,19):
        z=b*pow(2,-shift,q)%q
        orbit=[];state=z
        for j in range(q):
            for h in rot:
                state=((1<<h)*state-1)%q;orbit.append(state)
        # q periods cover the phase orbit. If its starting state is zero it
        # returns in positive time as well.
        if z==0:assert 0 in orbit
        if 0 in orbit:
            v=p%q;future=[]
            for _k in range(q):
                for h in word:
                    v=((1<<h)*v-1)%q;future.append(v)
            assert 0 in future
            c['phase_collision_transport_controls']+=1
        c['modular_phase_controls']+=1

# Compute intrinsic pure/charged complete prime trees, exactly rejecting
# duplicate ordinary supplies. Returns H,W and set of all vertices.
@lru_cache(None)
def closure(p):
    if p in (2,5) or not sp.isprime(p):return None
    fac=sp.factorint(p+1);H=fac.pop(2,0);W=fac.pop(5,0);seen={p}
    for q,k in fac.items():
        if k!=1:return None
        t=closure(int(q))
        if t is None:return None
        h,w,S=t
        if seen.intersection(S):return None
        seen.update(S);H+=h;W+=w
    assert Fraction((1<<H)*5**W,p)==prod(Fraction(q+1,q) for q in seen)
    return H,W,frozenset(seen)

pure=[];mixed=[]
for p0 in sp.primerange(3,20000):
    p=int(p0);t=closure(p)
    if t is None:continue
    H,W,_=t
    (pure if W==0 else mixed).append((p,H,W))
c['local_pure_complete_trees']=len(pure)
c['local_charged_complete_trees']=len(mixed)
examples={}
words=list(product((1,2,3,5,7,9),repeat=1))+list(product((1,2,3,5,7,9),repeat=2))+list(product((1,3,5,9),repeat=3))+list(product((1,3,5),repeat=4))
for p,H,W in pure+mixed[:250]:
    for wt in words:
        word=list(wt);A,B=affine(word);D=(A-1)*p-B
        if val(D,2)<=H:continue
        b,shift,rot,g,delta=exact(p,word,H,W)
        z=p;k=0
        for _ in range(6):
            ok=True
            for h in word:
                z=(1<<h)*z-1
                if z==5 or not sp.isprime(z):ok=False;break
            if not ok:break
            k+=1
        c['genuine_local_mu_positive_candidates']+=1
        if k==0:continue
        c['genuine_local_mu_positive_words']+=1
        if k>=2:c['genuine_local_repeated_mu_positive_words']+=1
        if W==0:
            c['genuine_pure_mu_positive_words']+=1
            if k>=5:
                assert all(h%4==1 for h in word)
                c['genuine_long_pure_mu_positive_words']+=1
            if any(h%2==0 for h in word):assert k<3
            elif any(h%4==3 for h in word):assert k<5
            hstar=next(h for h in rot if h!=1)
            q0=(1<<hstar)-1
            assert q0<=p
            assert k<min(sp.factorint(q0))
            c['genuine_pure_mersenne_period_caps']+=1
        else:
            if b&(b-1):
                ob=b>>val(b,2);ell=min(sp.factorint(ob));assert k<ell
                c['genuine_charged_odd_seed_caps']+=1
            elif b>1:
                q0=(1<<(val(b,2)+g[0]))-1;assert q0<=p
                assert k<min(sp.factorint(q0))
                c['genuine_charged_dyadic_seed_caps']+=1
        nu=val(D,5)-val(A-1,5) if (A-1)%5==0 else val(D,5)
        if nu<=0:
            examples.setdefault('mu_positive_nu_nonpositive_local',dict(p=p,H=H,W=W,word=word,k_at_least=k,mu=val(D,2)-H,nu=nu,seed=b,shift=shift))
            c['genuine_mu_positive_nu_nonpositive_words']+=1

# Independently check exact valuation identities for disjoint complete trees
# and hypothetical periodic-limit factors. No assertion these are E endpoints.
for _ in range(1000):
    selected=[];seen=set()
    for p,H,W in rng.sample(pure+mixed,min(30,len(pure+mixed))):
        T=closure(p)[2]
        if seen.intersection(T):continue
        seen.update(T);selected.append((p,H,W))
        if len(selected)>=4:break
    if not selected:continue
    R=prod(p for p,H,W in selected);HC=sum(H for p,H,W in selected);WC=sum(W for p,H,W in selected)
    F=Fraction((1<<HC)*5**WC,R)
    active=[x for x in selected if rng.randrange(2)]
    Ds=[];As=[];mus=[];nus=[];R0=R
    for p,H,W in active:
        word=[rng.randrange(1,8) for _ in range(rng.randrange(1,5))]
        A,B=affine(word);D=(A-1)*p-B
        F*=Fraction(p*(A-1),D);R0//=p
        Ds.append(D);As.append(A-1);mus.append(val(D,2)-H);nus.append(val(D,5)-val(A-1,5))
    assert vq(F,2)==HC-sum(val(D,2) for D in Ds)
    assert vq(F,5)==WC-sum(nus)
    assert F==Fraction((1<<HC)*5**WC*prod(As),R0*prod(Ds))
    assert -vq(F,2)==sum(mus)-(HC-sum(H for p,H,W in active))
    for q in (3,7,11,13,17,19,23):
        assert vq(F,q)==-val(R0,q)+sum(val(a,q) for a in As)-sum(val(D,q) for D in Ds)
    c['joint_rational_valuation_controls']+=1

# Max antichain calculation checked against brute force on small rooted forests.
for _ in range(600):
    n=rng.randrange(1,11);parent=[rng.randrange(i+1,n+1) for i in range(n)]
    wt=[rng.randrange(-10,21) for _ in range(n)]
    ancestors=[]
    for i in range(n):
        A=set();j=parent[i]
        while j<n:A.add(j);j=parent[j]
        ancestors.append(A)
    dp=[0]*n
    for i in range(n):dp[i]=max(0,wt[i],sum(dp[j] for j in range(i) if parent[j]==i))
    m=sum(dp[i] for i in range(n) if parent[i]==n);brute=0
    for mask in range(1<<n):
        inds=[i for i in range(n) if mask>>i&1]
        if any(j in ancestors[i] or i in ancestors[j] for i,j in combinations(inds,2)):continue
        brute=max(brute,sum(wt[i] for i in inds))
    assert m==brute
    c['antichain_weight_controls']+=1

# Exact known E checks, all outside literal H2.
for n in (60,87360,146361946186458562560000):
    f=sp.factorint(n);a=f.pop(2);e=f.pop(5);P=set(map(int,f));assert all(k==1 for k in f.values())
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    c['known_E_controls_outside_H2']+=1
    roots=[p for p in P if (2**a+1)%p==0];D2=set()
    for p in roots:
        t=closure(p);assert t is not None and not D2.intersection(t[2]);D2.update(t[2])
    D5=P-D2;Y=sum(val(p+1,2) for p in D5);X=e-sum(val(p+1,5) for p in D5)
    assert a-Y==sum(val(p+1,2) for p in D2) and X==val(2**a+1,5)+sum(val(p+1,5) for p in D2)
    for p in D2:
        chain=[];q=p
        while True:
            parents=[r for r in D2 if r>q and r+1==(1<<val(r+1,2))*q]
            if not parents:break
            assert len(parents)==1
            q=parents[0];chain.append(val(q+1,2))
        for j in range(1,len(chain)+1):
            for d in range(1,j+1):
                if j%d or chain[:j]!=chain[:d]*(j//d):continue
                H,W,_=closure(p)
                exact(p,chain[:d],H,W)
                c['known_E_pure_block_controls']+=1

print(json.dumps({'counts':dict(sorted(c.items())),'local_examples':examples},sort_keys=True,indent=2))
