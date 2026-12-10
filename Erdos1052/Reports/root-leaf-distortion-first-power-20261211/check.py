#!/usr/bin/env python3
"""Exact arithmetic regressions; no proof by sampling or official validation."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod, isqrt
import random, json

COUNT=Counter()

def factor(n):
    f=Counter(); d=2
    while d*d<=n:
        while n%d==0:
            n//=d; f[d]+=1
        d=3 if d==2 else d+2
    if n>1: f[n]+=1
    return f

def prime(n):
    return n>=2 and not any(n%d==0 for d in range(2,isqrt(n)+1))

def divisors(n):
    return sorted(prod(p**k for p,k in zip(factor(n),ks)) for ks in product(*(range(e+1) for e in factor(n).values())))

def mu(n):
    fs=factor(n)
    return 0 if max(fs.values(),default=0)>1 else (-1)**len(fs)

def phi(n):
    for p in factor(n): n=n//p*(p-1)
    return n

def cyclo(beta,b,d):
    v=prod((F(beta**(b*z)+1)**mu(d//z) for z in divisors(d)),start=F(1))
    assert v.denominator==1
    return v.numerator

def abundance(xs):
    return prod((F(x+1,x) for x in xs),start=F(1))

def W(v):
    return prod((F(q,q-1) for q in factor(v) if q!=2),start=F(1))

def root_tree(p):
    fs=factor(p+1)
    ordinary=set(fs)-{2,5}
    if not prime(p) or p in (2,5) or any(fs[q]!=1 for q in ordinary): return None
    labels={p}; leaves=set() if ordinary else {p}
    for q in ordinary:
        t=root_tree(q)
        if t is None or labels & t[0]: return None
        labels |= t[0]; leaves |= t[1]
    return labels,leaves

def ceil_power(root,leaf):
    d=1
    while leaf**d<root: d+=1
    return d

def pow_ge(base,exponent,target):
    if target<=1: return True
    if base<=1: return False
    if (base.bit_length()-1)*exponent>=target.bit_length(): return True
    return base**exponent>=target

def check_tree_collection(trees):
    seen=set()
    for r,L,S in trees:
        assert not seen&S
        seen|=S
        assert r==max(S) and L
        assert abundance(S).denominator in (1,r)
        COUNT['tree_cancellation']+=1
    return seen

def packet_bound(trees,Q,Pow,V,c,gamma):
    trees=sorted(trees,key=lambda x:min(x[1])); S=check_tree_collection(trees); F0=abundance(S)
    assert 1<=F0<2 and F0<V and V-F0< F(2,Pow) and Q<=3*Pow
    D=V.denominator; U=128*D; P=1; B=1; F_i=F(1); J=0
    fullB=prod(1+2*ceil_power(r,min(L)) for r,L,_ in trees)
    for i,(r,L,T) in enumerate(trees):
        assert F_i.denominator<=P and P%F_i.denominator==0
        assert V-F_i>=F(1,D*P)
        ell=min(L)
        tail=set().union(*(R for _,_,R in trees[i:]))
        tailrec=sum((F(1,q) for q in tail),F(0))
        assert tailrec**2*ell<=24**2
        assert (F0-F_i)**2*ell<=48**2
        COUNT['prefix_gap_tail']+=1
        if 4*D*P>Pow:
            assert Q< U*P and pow_ge(U,B,U*P)
            COUNT['crossing_cases']+=1
            break
        assert ell<=9216*D**2*P**2
        di=ceil_power(r,ell)
        assert U*P*r<=(U*P)**(1+2*di)
        B*=1+2*di; P*=r; F_i*=abundance(T); J+=1
        assert pow_ge(U,B,U*P)
        COUNT['recursion_steps']+=1
    if J==len(trees):
        assert pow_ge(U,B,U*P)
        COUNT['complete_recursions']+=1
    assert pow_ge(U,fullB,(Q+gamma**c-1)//gamma**c)
    COUNT['root_product_bound']+=1

def known_packet_checks():
    for a,e,ordinary in [(2,1,{3}), (6,1,{3,7,13}), (18,4,{3,7,11,13,19,37,79,109,157,313})]:
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in ordinary)==2**(a+1)*5**e*prod(ordinary)
        seen=set()
        for beta,gamma,N0 in [(2,5,a),(5,2,e)]:
            b=N0&-N0; u=N0//b
            for d in divisors(u):
                Q=cyclo(beta,b,d); N=b*d; R=prod(factor(d)); m=N//R
                roots=set(factor(Q))-{2,5}; trees=[]
                for r in roots:
                    tree=root_tree(r); assert tree is not None
                    S,L=tree; assert S<=ordinary and not seen&S
                    seen|=S; trees.append((r,L,S))
                S=set().union(*(s for _,_,s in trees)); F0=abundance(S)
                c=factor(Q)[gamma]+sum(factor(p+1)[gamma] for p in S)
                H=sum(factor(p+1)[beta] for p in S)
                assert Q*F0==beta**H*gamma**c
                f=F(Q,beta**(b*phi(d))); T=f*F0
                f0=f/F(1+beta**N,beta**N); V=T/f0
                assert V==F0*(1+F(1,beta**N))
                assert V.denominator<=3*gamma**c*prod(beta**(m*z)+1 for z in divisors(R) if z<R)
                assert prod(roots)==Q//gamma**factor(Q)[gamma]
                packet_bound(trees,Q,beta**N,V,c,gamma)
                COUNT['actual_packets']+=1
        assert seen==ordinary
        COUNT['actual_E']+=1

def normalization_checks():
    for beta,gamma in [(2,5),(5,2)]:
        for b in [1,2,4,8,16]:
            for d in range(1,70,2):
                R=prod(factor(d)); N=b*d; m=N//R
                Q=cyclo(beta,b,d)
                assert Q==cyclo(beta,m,R)
                f=F(Q,beta**(b*phi(d)))
                g=prod((F(1)+F(1,beta**(m*z)))**mu(R//z) for z in divisors(R))
                assert f==g and F(1,3)<=f<=3
                assert abs(f-1)<=F(4,beta**m)
                f0=f/(1+F(1,beta**N))
                K=prod(beta**(m*z)+1 for z in divisors(R) if z<R)
                assert f0.denominator<=K and f0.numerator<=K
                for c in range(0,5):
                    for j in range(-13,4):
                        T=F(beta)**j*gamma**c
                        if not F(1,3)<=T<=6: continue
                        V=T/f0
                        assert T.denominator<=3*gamma**c
                        assert V.denominator<=3*gamma**c*K
                        assert V==(T/f)*(1+F(1,beta**N))
                        COUNT['signature_denominators']+=1
                R0=1
                for q in factor(d):
                    Q0=cyclo(beta,m,R0); gg=F(Q0,beta**(m*phi(R0)))
                    assert (beta**N+1)%(Q*Q0)==0
                    ep=(-1)**(len(factor(R))-len(factor(R0)))
                    assert abs(f/(gg**ep)-1)<=F(4,beta**(m*q))
                    ordinary=set(factor_small_special(Q0)) # strip only 2 and 5; residual sentinel
                    assert bool(ordinary)==(not (beta==2 and m==2 and R0==1))
                    R0*=q; COUNT['proper_cores']+=1
                COUNT['normalizations']+=1

def factor_small_special(n):
    for p in (2,5):
        while n%p==0: n//=p
    return [] if n==1 else [n]

def local_forest_checks(rng):
    trees=[]
    for p in range(3,5000,2):
        t=root_tree(p)
        if t is not None:
            S,L=t
            if abundance(S)<2: trees.append((p,L,S))
    COUNT['intrinsic_trees']=len(trees)
    for _ in range(1000):
        sample=[]; S=set()
        for t in rng.sample(trees,rng.randint(1,5)):
            if not S&t[2] and abundance(S|t[2])<2: sample.append(t); S|=t[2]
        if not sample: continue
        F0=abundance(S); Q=prod(r for r,_,_ in sample)
        # Local relaxed inputs, not actual cyclotomic packets: exact positive
        # target with appropriate small error and product envelope, if present.
        for den in (1,2,3,5,11):
            z=F0*den
            V=F(z.numerator//z.denominator+1,den)
            error=V-F0
            Pow=(2*error.denominator-1)//error.numerator
            if Pow>=1 and Q<=3*Pow and error<F(2,Pow):
                packet_bound(sample,Q,Pow,V,0,5)
                COUNT['relaxed_target_controls']+=1
        COUNT['local_forest_profiles']+=1


def first_power_checks(rng):
    qs=[3,5,7,11,13,17,19]
    rows=[]
    for k in range(0,4):
        for comb in combinations(qs,k):
            for h in range(1,5):
                for exps in product((1,2),repeat=k):
                    value=2**h*prod(q**e for q,e in zip(comb,exps)); s=value-1
                    if s not in qs and prime(s): rows.append((s,dict(zip(comb,exps))))
    assert len({s for s,_ in rows})==len(rows)
    COUNT['local_prime_leaves']=len(rows)
    for _ in range(200):
        rr=rng.sample(rows,rng.randint(1,len(rows))); G={q for q in qs if rng.randrange(2)}
        for d0 in range(1,5):
            caps=Counter(q for s,fs in rr for q,e in fs.items() if e==1 and s+1>=q**d0)
            for B in (2,5,11):
                for r in (1,2,3):
                    chosen=Counter(); lhs=F(0); middle=F(0)
                    for s,fs in rr:
                        f=sorted(q for q,e in fs.items() if e==1 and q in G and q>B)
                        if len(f)<r+d0-1:continue
                        ss=f[:r]; assert all(s+1>=q**d0 for q in ss)
                        assert s-1>=prod(ss)
                        am=sum((F(1,r*q**r) for q in ss),F(0))
                        assert F(1,s-1)<=F(1,prod(ss))<=am
                        lhs+=F(1,s-1);middle+=am;chosen.update(ss)
                        COUNT['selected_first_power_AMGM']+=1
                    assert all(chosen[q]<=caps[q] for q in chosen)
                    rhs=sum((F(caps[q],r*q**r) for q in G if q>B),F(0))
                    assert lhs<=middle<=rhs
                    assert middle==sum((F(n,r*q**r) for q,n in chosen.items()),F(0))
                    COUNT['far_scale_profiles']+=1
    # Exact squarefull products with finite support and bounded powers.
    for mask in range(1<<len(qs)):
        ps=[q for i,q in enumerate(qs) if mask&(1<<i)]
        E=prod((1+F(1,(q-1)**2) for q in ps),start=F(1))
        partial=prod((1+sum((F(1,q**e)*F(q,q-1) for e in range(2,7)),F(0)) for q in ps),start=F(1))
        assert partial<=E<3
        if len(ps)<=4:
            values=[]
            for exps in product((0,2,3,4,5,6),repeat=len(ps)):
                v=prod(q**e for q,e in zip(ps,exps)); w=prod((F(q,q-1) for q,e in zip(ps,exps) if e),start=F(1)); values.append((v,w))
            assert sum((w/v for v,w in values),F(0))==partial
            for Y in (10,100,1000,10000):
                tail=sum((w/v for v,w in values if v>Y),F(0))
                # exp(6)<3^6, exact conservative fourth-power comparison.
                assert tail**4*Y<=3**24
                COUNT['squarefull_tail_controls']+=1
        COUNT['squarefull_euler_controls']+=1


def main():
    rng=random.Random(1052)
    known_packet_checks(); normalization_checks(); local_forest_checks(rng); first_power_checks(rng)
    print(json.dumps(COUNT,sort_keys=True))
    print('PASS: exact arithmetic regressions; not a Lean proof, actual H2 witness, or proof by sampling.')

if __name__=='__main__': main()
