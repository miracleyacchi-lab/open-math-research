#!/usr/bin/env python3
"""Exact arithmetic regressions, NOT a proof of the universal inequalities."""
from itertools import combinations, product
from math import gcd, prod
from collections import Counter
from random import Random
from fractions import Fraction as F
from sympy import isprime


def case(beta,k,C,Bs,hs,counts):
    Q=C*prod(Bs); d=Q-beta**k
    if not (0<d<beta**k and gcd(Q,beta)==1): return
    Hs=[beta**h for h in hs]; ps=[H*B-1 for H,B in zip(Hs,Bs)]
    if any(p<3 or p%2==0 for p in ps) or len(set(ps))!=len(ps): return
    f=C*prod(ps)-beta**(k+sum(hs))
    if f<=0:return
    counts['positive_profiles']+=1
    A=prod(Bs); M=min(beta**k,*Hs)
    assert (A*f-(-1)**len(Bs)*d)%M==0
    if A>1:
        assert Q<d*A*(A*f+d)
        counts['active_cut']+=1
    for i,(H,B,p) in enumerate(zip(Hs,Bs,ps)):
        P=A//B; ds=H*d-C*P
        assert ds>0
        assert gcd(P,ds)==1
        T=min(beta**(k+hs[i]),*(Hs[j] for j in range(len(Bs)) if j!=i))
        assert (P*f-(-1)**(len(Bs)-1)*ds)%T==0
        if P>1: assert Q<d*P*(P*f+ds)
        counts['singleton_cuts']+=1
    if not all(isprime(p) for p in ps):
        counts['composite_profiles']+=1
        return
    counts[f'prime_profiles_beta{beta}']+=1
    if min(hs)==0: counts['zero_height_prime_profiles']+=1
    if len(Bs)>=5: counts['long_prime_profiles']+=1
    if 1 in Bs:
        assert beta==2 and Q<2*d*(f+1)
        counts['pure_leaf_prime_profiles']+=1
    else:
        assert min(Hs)<=f+C
        assert Q*C*C < (C+f)**3*d**3
        if C>=f:
            assert Q<4*C*d**3
            assert Q<20*d**7*f
            counts['C_ge_f_prime_profiles']+=1
        else:
            assert Q<8*d**3*f**3
            counts['C_lt_f_prime_profiles']+=1
    assert Q < max(8*d**3*f**3,20*d**7*f)
    counts['prime_obstruction']+=1


def affine_case(k,C,q,r,h,j,l,decorated,counts):
    Q=C*q*r; d=Q-2**k
    if not (0<d<2**k):return
    H,J,L=2**h,2**j,2**l
    b=q if decorated else 1
    p=H-1 if decorated else H*q-1
    s=H*L*q-(L*b+1); t=J*r-1
    if min(p,s,t)<3 or len({p,s,t})<3:return
    if decorated: assert s==L*q*p-1
    else: assert s==L*p-1
    f=C*s*t-2**(k+h+j+l)
    if f<=0:return
    A=q*r; R=L*b+1; M=A*f+d
    assert H*d*(1 if decorated else q)>Q
    assert J*r*d>Q
    assert (A*f-d)%min(2**k,L,J)==0
    assert (A*f-R*d)%min(2**k,H*L,J)==0
    counts['affine_congruence_profiles']+=1
    if not all(isprime(x) for x in [q,r,p,s,t]):return
    assert Q<d*A*(1+b*d)*(A*f+d)
    counts['decorated_prime_profiles' if decorated else 'nested_prime_profiles']+=1


def main():
    counts=Counter()
    for beta in [2,3,5,7]:
        bases=[b for b in range(1,16) if gcd(b,beta)==1]
        for m in [2,3,4]:
            for Bs in combinations(bases,m):
                for C in [1,2,3,5,7,11,17]:
                    if gcd(C,beta)!=1:continue
                    Q=C*prod(Bs); k=0
                    while beta**(k+1)<Q:k+=1
                    if not 0<Q-beta**k<beta**k:continue
                    hs0=range(1,5) if beta==2 else range(0,4)
                    for hs in product(hs0,repeat=m):
                        case(beta,k,C,Bs,hs,counts)
    rng=Random(1052)
    for beta in [2,3,5,7]:
        for m in range(5,13):
            for _ in range(60):
                bases=[b for b in range(2,100) if gcd(b,beta)==1 and b%2==(beta==2)]
                Bs=rng.sample(bases,m); C=rng.choice([c for c in range(1,51) if gcd(c,beta)==1]); Q=C*prod(Bs)
                k=0
                while beta**(k+1)<Q:k+=1
                d=Q-beta**k
                if not 0<d<beta**k:continue
                hs=[]; used=set()
                for B in Bs:
                    h=1 if beta==2 else 0
                    while h<=36:
                        p=beta**h*B-1
                        if p not in used and (p+1)*d>2*m*Q and isprime(p):
                            used.add(p);hs.append(h);break
                        h+=1
                    else:break
                if len(hs)==m:case(beta,k,C,Bs,hs,counts)
    for q,r in product([3,5,7,11,13,17,19,23,29,31],repeat=2):
        if q==r:continue
        for C in [1,3,5,7,9,17,31,101]:
            Q=C*q*r;k=Q.bit_length()-1
            for h,j,l in product(range(1,7),repeat=3):
                for decorated in [False,True]:affine_case(k,C,q,r,h,j,l,decorated,counts)
    # Exact rational coefficient margins; inherited Fibonacci estimate is not tested by these.
    for alpha,m,fib,u in [(F(1,20),3,5,F(264,1000)),(F(7,200),4,8,F(291,1000)),(F(23,1000),5,13,F(307,1000)),(F(1,40),4,8,F(206,1000)),(F(1,40),3,5,F(129,1000))]:
        b=alpha+F(1,10**6);rho=1-alpha
        assert alpha*fib/rho<u
        assert 3*(b+u)<1 and 7*b+u<1
        counts['checkpoint_margins']+=1
    b=F(25001,1000000);u=F(129,1000)
    assert 2*b+2*F(410,1000)+u<1 and 3*b+F(410,1000)<1
    assert 2*b+3*F(273,1000)+u<1 and 3*b+2*F(273,1000)<1
    counts['affine_margins']=4
    for m,fib in [(2,3),(3,5),(4,8),(5,13),(6,21),(7,34),(8,55)]:
        alpha=F(1,4*(fib+1)); u=alpha*fib/(1-alpha)
        assert 3*(alpha+u)<1 and 7*alpha+u<1
        counts['all_length_margins']+=1
    print(dict(sorted(counts.items())))

if __name__=='__main__':main()
