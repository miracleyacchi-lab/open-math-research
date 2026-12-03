"""Independent e=2,4 verification with the entire five-source path pinned."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import prod
from sympy import factorint, isprime


@lru_cache(maxsize=None)
def certify_prime(p):
    if p == 2:
        return
    divisors = factorint(p-1)
    assert prod(r**v for r,v in divisors.items()) == p-1
    for r in divisors:
        certify_prime(int(r))
    # Construct an element of exact order p-1; then phi(p) >= p-1.
    for g in range(2,p):
        if pow(g,p-1,p) == 1 and all(pow(g,(p-1)//int(r),p) != 1 for r in divisors):
            return
    raise AssertionError(('not certified prime',p))


def collision_free(e):
    supplied = set()
    to_expand = [5**e+1]
    while to_expand:
        source = to_expand.pop(0)
        factors = factorint(source)
        assert prod(q**v for q,v in factors.items()) == source
        for q,v in factors.items():
            q=int(q)
            certify_prime(q)
            if q in (2,5):
                continue
            if q in supplied or v >= 2:
                return False
            supplied.add(q)
            to_expand.append(q+1)
    return True


@lru_cache(maxsize=100000)
def possible_prime(n):
    return bool(isprime(n))


def binary_charge(a):
    n = 2**a+1
    v = 0
    while n%5==0:
        n//=5
        v+=1
    return v


def run(m,e):
    fixed={2:(7,13),4:(79,157,313)}[e]
    if m<3:
        return 0,0,[]
    C0=Fraction(4,3)*Fraction(5**e+1,5**e)*prod(Fraction(p+1,p) for p in fixed)
    A0=6 if e==2 else 8
    W0=0 if e==2 else 1
    hits=[]
    entered=0
    eligible=0

    def visit(left, anchor, tips, used, C, A, W):
        nonlocal entered,eligible
        entered+=1
        if not left:
            if A>=11 and W+binary_charge(A)==e:
                eligible+=1
                if C*(2**A+1)==2**(A+1):
                    hits.append(2**A*5**e*prod(used))
            return
        # Integer bisection for  ((b+1)/(b-1))^left > T_a/C.
        a=max(11,A+left)
        while 2**(a+1)*C.denominator <= (2**a+1)*C.numerator:
            a+=1
        num,den=2**(a+1)*C.denominator,(2**a+1)*C.numerator
        def ok(b):
            return (b+1)**left*den > (b-1)**left*num
        if not ok(anchor+1):
            return
        low=anchor+1
        high=2*low
        while ok(high):
            low,high=high,2*high
        while high>low+1:
            mid=(low+high)//2
            if ok(mid):
                low=mid
            else:
                high=mid
        for k in range(len(tips)+1):
            for take in combinations(tips,k):
                J=prod(take)
                remaining=tuple(t for t in tips if t not in take)
                for w in range(e-W+1):
                    j=J*5**w
                    if 2*j > low+1:
                        break
                    for h in range(1,(low+1).bit_length()+1):
                        b=(j<<h)-1
                        if b>low:
                            break
                        if b<=anchor or b in used or (h==1 and k+w==1) or not possible_prime(b):
                            continue
                        p=b
                        path=[]
                        while p not in used and possible_prime(p):
                            path.append(p)
                            l=len(path)-1
                            C1=C*Fraction((b+1)<<l,p)
                            if C1 >= 2:
                                break
                            visit(left-1,b,remaining+(p,),used.union(path),C1,A+h+l,W+w)
                            p=2*p-1
    visit(m-3,5,(3,),{3,*fixed},C0,A0,W0)
    return entered,eligible,hits


if __name__ == '__main__':
    from sys import argv
    n=int(argv[1]) if len(argv)>1 else 13
    survivors=[e for e in range(2,41) if collision_free(e)]
    assert survivors == [2,4]
    print('Certified collision-free exponents',survivors,flush=True)
    for m in range(2,n+1):
        for e in survivors:
            entered,eligible,hits=run(m,e)
            assert hits==([146361946186458562560000] if (m,e)==(7,4) else [])
            print(m,e,entered,eligible,hits,flush=True)
