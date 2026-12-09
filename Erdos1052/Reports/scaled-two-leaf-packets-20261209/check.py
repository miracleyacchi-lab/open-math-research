from fractions import Fraction as F
from itertools import combinations
from math import prod,isqrt
from collections import Counter


def isprime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def check():
    counts=Counter()
    eta=F(1,10000)
    C=2**20
    for q in range(7,201):
        if not isprime(q):continue
        y=F(1,4**q)
        assert (1+y)/(1-y/15)<1+F(11,10)*y
        assert 32*F(1,C)<eta
        counts['tail_and_scale_thresholds']+=1
        # If one path has F_path-1 >= (1-eta)*y, use the global
        # lower bound on every label and the upper bound on this leaf.
        low=F(10,11)/y+1
        high=2/((1-eta)*y)+2
        candidates=[]
        for w in (0,1):
            for h in range(1,2*q+5):
                if low<=2**h*5**w<=high:candidates.append((h,w))
        assert candidates==[(2*q,0),(2*q+1,0),(2*q-2,1)]
        assert (2**(2*q)-1)%3==0
        counts['leaf_candidate_controls']+=1
        # All effective multipliers congruent 2 mod 3 (3 absent).
        pure=2/y-1
        assert pure.denominator==1
        assert (2*int(pure)-1)%5==3
        assert (2*(2*int(pure)-1)-1)%5==0
        assert (pure+1)/(pure-F(1,4)) < 1+(1-eta)*y
        assert 2*(pure+1)/(2*pure-1-F(1,4)) < 1+(1-eta)*y
        counts['pure_path_bounds']+=2
        mixed=F(5,4)/y-1
        assert mixed.denominator==1
        # first multiplier 2 is incompatible with the global upper bound
        assert 2*(mixed+1)/(2*mixed-1) > 1+F(11,10)*y
        assert (mixed+1)/(mixed-F(1,16))<1+(1-eta)*y
        parent=8*mixed-1
        assert parent-1==10*(1/y-1)
        # If actual parent were divisible by 11 it would already fail.
        hits=[j for j in range(10) if (1+2**j*(int(parent)-1))%11==0]
        assert len(hits)==1
        counts['mixed_path_modular_controls']+=1
        for n in range(9):
            end=1+2**n*(parent-1)
            upper=8*2**n*(mixed+1)/(end-F(1,4))
            assert upper==1/(1-y+3*y/(40*2**n))
            assert upper<1+(1-eta)*y
            counts['mixed_path_bounds']+=1
        counts['mixed_path_bounds']+=2
        # From two leaves in the same window and at most one mixed leaf,
        # at least one pure Mersenne exponent is within 2q+1..2q+20.
        L=F(10,11)/y
        U=C/y
        hs=[h for h in range(1,2*q+25) if L<=2**h-1<=U]
        assert min(hs)==2*q and max(hs)==2*q+20
        counts['mersenne_window_controls']+=1
    # Direct finite Mobius-product checks (not actual E configurations).
    def normalized(beta,m,R):
        f=F(1)
        for n in range(len(R)+1):
            for S in combinations(R,n):
                term=1+F(1,beta**(m*prod(S)))
                f=f*term if (len(R)-n)%2==0 else f/term
        return f
    rs=list(combinations((7,11,13,17,19,23),2))+[(7,11,13,17)]
    for R in rs:
        f=normalized(2,2,R)
        y=F(1,4**min(R))
        v=F(5,4)/f
        assert 1+y<v<1+F(11,10)*y
        counts['mobius_product_controls']+=1
    for k,v in sorted(counts.items()):print(f'{k}={v}')
    print('TOTAL_CONTROL_GROUPS='+str(sum(counts.values())))
    print('PASS')


if __name__=='__main__':check()
