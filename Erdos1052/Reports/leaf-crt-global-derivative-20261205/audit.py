from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import prod, gcd
from random import Random
import json
import sympy as sp

@lru_cache(None)
def tree(p):
    fs=sp.factorint(p+1); M=2**fs.pop(2,0)*5**fs.pop(5,0)
    if any(e!=1 for e in fs.values()): raise ValueError('repeated ordinary factor')
    return p,M,tuple(tree(int(v)) for v in sorted(fs))
def vertices(t):
    yield t
    for c in t[2]: yield from vertices(c)
@lru_cache(None)
def size(t): return 1+sum(size(c) for c in t[2])
@lru_cache(None)
def leaves(t): return sum(leaves(c) for c in t[2]) if t[2] else 1

def weights(t,A=1):
    yield t[0],A
    for c in t[2]: yield from weights(c,A*((t[0]+1)//c[0]))

def signed(t,r):
    p,M,ch=t
    if not ch: return {p:r},r
    r0=r%M; B=0; k={}
    for c in ch:
        pc=c[0]; C=(p+1)//pc; rc=(r-r0)*pow(C,-1,pc)%pc
        kc,Sc=signed(c,rc);k.update(kc);B+=C*Sc
        assert 0<=Sc<leaves(c)*pc and Sc%pc==rc
    carry,rem=divmod(B+r0-r,p+1); assert rem==0 and 0<=carry<=leaves(t)-1
    k[p]=r0-carry; S=B+k[p]
    assert S%p==r and 0<=S<leaves(t)*p
    return k,S

def caps(t): return {v[0]:v[0]-1 if not v[2] else v[1]+leaves(v)-2 for v in vertices(t)}

def repr_res(t,r,offset=None):
    w=dict(weights(t)); sh={v[0]:leaves(v)-1 for v in vertices(t)}
    if offset is None:offset={p:0 for p in w}
    r0=(r-sum(w[p]*(sh[p]+offset[p]) for p in w))%t[0]
    k,_=signed(t,r0); k={p:k[p]+sh[p]+offset[p] for p in k}
    assert sum(w[p]*k[p] for p in w)%t[0]==r%t[0]
    for p,b in caps(t).items():assert offset[p]<=k[p]<=offset[p]+b
    return k

def eval_tree(t,k,z,mod):
    p,M,ch=t
    return (M*prod(eval_tree(c,k,z,mod) for c in ch)-pow(z,k[p],mod))%mod

def source(beta,n):
    Q=beta**n+1; gamma=7-beta; c=1; x=Q
    while x%gamma==0:x//=gamma;c*=gamma
    fs=sp.factorint(x); assert all(e==1 for e in fs.values())
    ts=[tree(int(p)) for p in sorted(fs)]; vs=[v[0] for t in ts for v in vertices(t)]
    assert len(vs)==len(set(vs))
    return Q,c,x,ts,vs

def F(labels):return prod((Fraction(p+1,p) for p in labels),start=Fraction(1))

def U(b):
    # elementary upper bound on the full smooth-grid reciprocal tail at 2^b
    return Fraction(2*(b+1)**2+4,2**b)

def check_profile(Q,c,R,ts,vs,q,k,check_two=False):
    # D is negative derivative of c*product P_i at 1
    D=sum(Q//t[0]*sum(A*k[v] for v,A in weights(t)) for t in ts)
    assert D%c==0
    S=Fraction(D,Q)
    assert S<=max(k.values(),default=0)*(F(vs)-1)
    lifted=[]
    for t in ts:
        p=t[0]
        if q%p==0:continue
        # v_p(Q)=1 (Q=cR with R squarefree)
        alpha=(1-Q*pow(q,-1,p))%(p*p)
        val=eval_tree(t,k,alpha,p*p)
        condition=(D+q)%p==0
        assert (val==0)==condition
        if condition:lifted.append(p)
    Rlift=prod(lifted);assert (D+q)%Rlift==0
    assert D+q>=gcd(c,q)*Rlift
    if check_two:
        assert q==2 and c in (1,2)
        assert D+q<Q and Rlift<R
    if Rlift==R:
        j=next(j for j in range(1,c+1) if (j*R-q)%c==0)
        assert S>=Fraction(j,c)-Fraction(q,Q)
    return len(lifted),Rlift==R

counts=dict(trees=0,all_residue_checks=0,offset_checks=0,strict_leaf_cap_improvements=0,unary_trees=0,forest_controls=0,profiles=0,binary_mark_profiles=0,lifted_root_occurrences=0,full_lifts=0,vacuous_lifts=0,two_source_caps_checked=0,two_source_profiles=0,tail_checks=0,small_mark_anchor_checks=0)
examples=[]; rng=Random(105220261205)
for p0 in sp.primerange(3,2500):
    p=int(p0)
    if p==5:continue
    try:t=tree(p)
    except ValueError:continue
    vs=[v[0] for v in vertices(t)]
    if len(set(vs))!=len(vs) or F(vs)>=2:continue
    counts['trees']+=1
    for r in range(p):repr_res(t,r);counts['all_residue_checks']+=1
    for _ in range(3):
        repr_res(t,rng.randrange(p),{v:rng.randrange(10) for v in vs});counts['offset_checks']+=1
    old=1+max(v[0]-1 if not v[2] else v[1]+size(v)-2 for v in vertices(t));new=1+max(caps(t).values())
    assert new<=old
    if all(len(v[2])<=1 for v in vertices(t)):
        counts['unary_trees']+=1
        assert leaves(t)==1
        assert new==max(v[0] if not v[2] else v[1] for v in vertices(t))
    if new<old:
        counts['strict_leaf_cap_improvements']+=1
        if len(examples)<8:examples.append(dict(p=p,old=old,new=new,vertices=size(t),leaves=leaves(t)))
    for b in range(1,13):
        assert sum((Fraction(1,p) for p in vs if p>2**b),Fraction(0))<=U(b)
        counts['tail_checks']+=1

# The three known complete balances with 5 as the only possible repeated ordinary odd base.
# These are not within the H2 exponent restrictions.
for a,e,N in [(2,1,60),(6,1,87360),(18,4,146361946186458562560000)]:
    Q2,c2,R2,T2,V2=source(2,a);Q5,c5,R5,T5,V5=source(5,e)
    assert len(set(V2+V5))==len(V2+V5)
    assert 2**a*5**e*prod(V2+V5)==N
    assert Q2*Q5*prod(p+1 for p in V2+V5)==2**(a+1)*5**e*prod(V2+V5)
    for Q,c,R,ts,vs in [(Q2,c2,R2,T2,V2),(Q5,c5,R5,T5,V5)]:
        counts['forest_controls']+=1
        assert F(vs)<2-Fraction(2,Q)
        for bits in product(range(2),repeat=len(vs)):
            k=dict(zip(vs,bits))
            l,full=check_profile(Q,c,R,ts,vs,2,k,check_two=(c in (1,2)))
            counts['profiles']+=1;counts['binary_mark_profiles']+=1;counts['lifted_root_occurrences']+=l;counts['full_lifts']+=int(full and R>1);counts['vacuous_lifts']+=int(full and R==1)
        # Test complete simultaneous lift with q=c*? no imposed degree bound except k<p.
        for q in range(2,11):
            if gcd(q,R)!=1:continue
            for _ in range(30):
                k={v:rng.randrange(q) for v in vs}
                l,full=check_profile(Q,c,R,ts,vs,q,k)
                counts['profiles']+=1;counts['lifted_root_occurrences']+=l;counts['full_lifts']+=int(full and R>1);counts['vacuous_lifts']+=int(full and R==1)
                if full and R>1 and q<=R//2:
                    b=1
                    while 2*(q-1)*U(b)>=Fraction(1,2*c):b+=1
                    assert any(v<=2**b and k[v]>0 for v in vs)
                    counts['small_mark_anchor_checks']+=1
            # Construct each full lift by marking only each true root; test congruence independently.
            k={v:0 for v in vs}
            for t in ts:
                p=t[0];k[p]=(-q*pow(Q//p,-1,p))%p
            l,full=check_profile(Q,c,R,ts,vs,q,k)
            assert full
            counts['profiles']+=1;counts['lifted_root_occurrences']+=l;counts['full_lifts']+=int(R>1);counts['vacuous_lifts']+=int(R==1)
# Independent exhaustive simultaneous cap checks, for every qualifying small exact control.
for a,e in [(2,1),(6,1),(18,4)]:
    srcs=[source(2,a),source(5,e)]
    Q2,c2,R2,_,_=srcs[0];Q5,c5,R5,_,_=srcs[1]
    for q in [2,5,10,25,50]:
        if q%c2 or q%c5 or gcd(q,R2*R5)!=1 or 16*q>min(Q2,Q5):continue
        for K2,K5 in [(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(2,2),(3,1),(4,1),(5,1)]:
            # Both cap maxima are tested separately, no combined exponential product needed.
            statuses=[]
            for (Q,c,R,ts,vs),K in zip(srcs,(K2,K5)):
                # exact subset sum of the integer negative derivative contributions modulo R
                # independently generated from the local derivative weights
                weights_global=[Q//t[0]*A for t in ts for _,A in weights(t)]
                attainable={0}
                for w in weights_global:
                    attainable={(d+w*k)%R for d in attainable for k in range(K+1)}
                ok=(-q)%R in attainable
                statuses.append(ok)
                counts['two_source_profiles']+=1
            assert not all(statuses)
            counts['two_source_caps_checked']+=1
print(json.dumps(dict(counts=counts,examples=examples),indent=2,sort_keys=True))
