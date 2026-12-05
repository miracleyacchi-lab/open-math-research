from fractions import Fraction as F
from itertools import combinations, product
from math import prod, gcd, lcm
import random, json
from sympy import factorint

def val2(n):
    n=abs(n)
    assert n
    return (n&-n).bit_length()-1

def allsub(r):
    return [tuple(i for i in range(r) if m>>i&1) for m in range(1<<r)]

def mon(x,I):
    return prod((x[i] for i in I),start=F(1))

rng=random.Random(1052)
counts=dict(height_identity=0,half_charge=0,source_endpoints=0,monomial_bounds=0,dyadic_denominator=0,signed_bound=0,integer_clearing=0,ratio_weights=0,ratio_prime_support=0,valuation_tie=0,chain_height=0,algebraic_pair_complements=0)
for u,v,w in product(range(31),repeat=3):
    assert u+v+w+abs(u-v)==2*max(u,v)+w
    assert min(2*u,2*v)<=u+v
    counts['height_identity']+=1;counts['half_charge']+=1
# Actual source factorization controls, NOT unitary-perfect examples or infinite ray families.
for a in range(4,81):
    Q=2**a+1
    fs=factorint(Q)
    ordinary=[int(p) for p,e in fs.items() if p not in (2,5) and e==1]
    if len(ordinary)<2:continue
    for _ in range(10):
        r=rng.randint(2,min(5,len(ordinary)))
        ps=tuple(rng.sample(ordinary,r)); C=Q//prod(ps)
        a0=rng.randint(1,a-r)
        S=a-a0
        cuts=[0,*sorted(rng.sample(range(1,S),r-1)),S]
        H=[b-c for c,b in zip(cuts,cuts[1:])]
        x=[F(p,2**h) for p,h in zip(ps,H)]
        alpha=x[:];alpha[rng.randrange(r)]/=1+F(1,2**a)
        L=F(2**a0,C)
        assert prod(x)==L*(1+F(1,2**a)) and prod(alpha)==L
        counts['source_endpoints']+=1
        subs=allsub(r);m=min(H);proper=subs[:-1]
        for I in subs:
            xi,ai=mon(x,I),mon(alpha,I);hi=sum(H[i] for i in I)
            assert 0<=xi-ai<=ai*F(1,2**a)
            assert xi.denominator==2**hi
            counts['monomial_bounds']+=1;counts['dyadic_denominator']+=1
        for _ in range(10):
            coeff=[F(rng.randint(-9,9),rng.randint(1,7)) for I in proper]
            D=lcm(*(c.denominator for c in coeff))
            fx=sum(c*mon(x,I) for c,I in zip(coeff,proper));fa=sum(c*mon(alpha,I) for c,I in zip(coeff,proper))
            K=sum(abs(c)*mon(alpha,I) for c,I in zip(coeff,proper))
            assert abs(fx-fa)<=K*F(1,2**a)
            assert (D*2**(S-m)*fx).denominator==1
            counts['signed_bound']+=1;counts['integer_clearing']+=1
            # For any exact cancellation, minimal 2-valuation must tie.
            terms=[c*D*2**(S-m)*mon(x,I) for c,I in zip(coeff,proper) if c]
            if len(terms)>1 and sum(terms)==0:
                vals=[val2(t.numerator) for t in terms];assert vals.count(min(vals))>=2
                counts['valuation_tie']+=1
        for I,J in combinations(subs,2):
            U=set(I)-set(J);V=set(J)-set(I)
            u=sum(H[i] for i in U);v=sum(H[i] for i in V);w=S-u-v
            RR=mon(x,I)/mon(x,J)
            assert val2(RR.numerator*RR.denominator)==abs(u-v)
            assert u+v+w+abs(u-v)==2*max(u,v)+w
            for i,p in enumerate(ps):
                assert ((RR.numerator%p==0)-(RR.denominator%p==0))==((i in U)-(i in V))
                counts['ratio_prime_support']+=1
            counts['ratio_weights']+=1
        for perm in (list(range(r)),list(reversed(range(r)))):
            charges=[sum(H[i] for i in perm[:k]) for k in range(r)]
            assert all(y-x>=m for x,y in zip(charges,charges[1:]))
            counts['chain_height']+=1
# Explicit cancellation fixtures, including coefficients of different valuations.
for _ in range(1000):
    terms=[rng.randint(-500,500) or 1 for _ in range(rng.randint(2,8))]
    terms.append(-sum(terms));terms=[t for t in terms if t]
    vals=[val2(t) for t in terms];assert vals.count(min(vals))>=2
    counts['valuation_tie']+=1
for r in range(3,12):
    for I,J in combinations(list(combinations(range(r),2)),2):
        union=set(I)|set(J)
        if len(union)==4:
            covers=(set(range(r))-set(I)) | (set(range(r))-set(J))
        else:
            K=tuple(set(I)^set(J))
            covers=(set(range(r))-set(I)) | (set(range(r))-set(J)) | (set(range(r))-set(K))
        assert covers==set(range(r));counts['algebraic_pair_complements']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
