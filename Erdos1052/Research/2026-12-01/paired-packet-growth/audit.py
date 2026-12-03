#!/usr/bin/env python3
"""Integer/Fraction regression and rigorous lower-bound calculator.
Not an exhaustive search for unitary perfect numbers."""
from fractions import Fraction as Q
from math import isqrt, prod
import json


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def fac(n):
    out = {}; d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0)+1; n //= d
        d += 1
    if n > 1: out[n] = 1
    return out


def divisors(n):
    ds = [1]
    for p,e in fac(n).items():
        ds = [d*p**i for d in ds for i in range(e+1)]
    return sorted(ds)


def mu(n):
    f = fac(n)
    return 0 if any(e > 1 for e in f.values()) else (-1)**len(f)


def phi(n):
    return prod((p-1)*p**(e-1) for p,e in fac(n).items())


def norm(base, d):
    # Phi_{2d}(base) / base^phi(d), for odd d, using base^(j)+1.
    assert base >= 2 and d%2==1
    return prod((1+Q(1,base**j))**mu(d//j) for j in divisors(d))


def ceil(x): return -(-x.numerator//x.denominator)


def normalized_grid(numerator_base, denominator_base, w):
    """N=pb^w * db^integer. Nearest N above and below 1."""
    a=numerator_base**w
    if denominator_base==2:
        b=1<<(a.bit_length()-1)
    else:
        lo,hi=0,a.bit_length()
        while lo+1<hi:
            mid=(lo+hi)//2
            if denominator_base**mid<=a: lo=mid
            else: hi=mid
        b=denominator_base**lo
    assert b<a<b*denominator_base
    return Q(a,b), Q(a,b*denominator_base)


def cheap_count(f, cap, n):
    # product of t factors >=f, strict total product < cap;
    # Bernoulli: t*(f-1) < cap-1.
    if f <= 1: return n
    return min(n,ceil((cap-1)/(f-1))-1)


def layers(n, x, pb, db, cap, mincost, max_w=512):
    """x is a proven lower bound on the packet normalization base.
    Returns two rigorous layer-cake lower bounds; exact-grid relaxation may
    dominate the elementary power bound. No floating point used."""
    e=0; g=0; upper=None; lower=None; active=[]
    for w in range(max_w+1):
        if w<mincost:
            e+=n; g+=n; continue
        B=pb**w
        if x>=2*(B+1):
            f=Q(1)+Q(1,2*B)
            e+=n-cheap_count(f,cap,n)
        up,down=normalized_grid(pb,db,w)
        upper=up if upper is None else min(upper,up)
        lower=down if lower is None else max(lower,down)
        f=upper*(1-Q(1,x)) if lower<1-Q(1,x) else Q(1)
        t=cheap_count(f,cap,n)
        g+=n-t
        if t<n: active.append(w)
    return dict(elementary=e,exact_grid=g,best=max(e,g),last_nonzero_layer=max(active,default=mincost-1))


def controls():
    # Exact source products for actual a,e (all outside H2's e>=41).
    tests=[(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])]
    count=0
    for a,e,P in tests:
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
        def closure(Q0):
            S=set(fac(Q0))-{2,5}; todo=list(S)
            while todo:
                for q in fac(todo.pop()+1):
                    if q not in (2,5) and q not in S: S.add(q); todo.append(q)
            return S
        seen=set()
        for source in (2**a+1,5**e+1):
            S=closure(source); assert not seen&S; seen|=S
            h=sum(fac(p+1).get(2,0) for p in S)+fac(source).get(2,0)
            w=sum(fac(p+1).get(5,0) for p in S)+fac(source).get(5,0)
            assert prod(Q(p+1,p) for p in S)==Q(2**h*5**w,source)
            count+=1
        assert seen==set(P)
    return count


def identity_tests():
    # Exhaustively check the telescoping normalized identity for the
    # specified finite regression domain (including nonsquarefree d).
    count=0
    for base in (4,5,25,625):
        for d in range(1,30,2):
            for q in (3,5,7,11):
                if d%q==0: continue
                for j in (1,2):
                    # Avoid materializing huge integer powers for irrelevant
                    # regression combinations. Every tested identity exact.
                    if d*q**j>800: continue
                    left=prod(norm(base,d*q**i) for i in range(j+1))
                    right=norm(base**(q**j),d)
                    assert left==right
                    c=d//prod(fac(d))
                    x=base**(q**j*c)
                    assert 1-Q(1,x)<right<Q(x,x-1)
                    count+=1
    return count


def gap_tests():
    count=0
    for pb,db in [(5,2),(2,5)]:
        for w in range(1,9):
            B=pb**w
            for j in range(1,w+1):
                for h in range(-3*w-4,4):
                    n=Q(pb**j)*Q(db)**h
                    for x in [2*(B+1),2*(B+1)+1,4*(B+1)]:
                        if n<=1-Q(1,x): continue
                        assert n>1
                        assert n*(1-Q(1,x))>=1+Q(1,2*B)
                        count+=1
    return count


def odd_prime_table():
    ps=[p for p in range(3,200,2) if prime(p)]; rows=[]
    old={2:5,3:58,4:226,5:618,6:1479,7:3281,8:6995,9:14485,10:29527}
    for k in range(2,17):
        q=ps[k-1]; N=2**(k-1)
        binary=layers(N,4**q,5,2,Q(3,2),1,1024)
        five=layers(N,5**q,2,5,Q(2),2,1024)
        Y=max(0,five['best']-1)
        # Transfer 5^X>2^Y. Safe weaker integer form 7X>3Y.
        transfer_X=3*Y//7+1
        rows.append(dict(k=k,q_min=q,groups=N,binary=binary,five=five,transfer_X_from_five=transfer_X,prior_binary=old.get(k)))
    return rows


def prime_power(q,m,max_w=1024):
    """Odd-e binary side, s=q^m, q!=3. Eligible j>=2 with c=q^(j-1)=1 mod3.
    Their costs cannot be zero by forced Mersenne leaf compositeness.
    Sum layer bounds over the SAME eligible packet collection, permitting
    a different high-c subset at each w. Also charge d=1 its cost 1.
    """
    assert prime(q) and q>3 and m>=1
    cs=[q**j for j in range(1,m) if pow(q,j,3)==1]
    # Do not form 4^c for huge c. For each w, compute the least c needed.
    answer=1+len(cs); B=1
    for w in range(1,max_w+1):
        B*=5
        # 4^c>=2(B+1) iff c>=ceil(log4(2(B+1)))
        cmin=((2*(B+1)-1).bit_length()+1)//2
        eligible=sum(c>=cmin for c in cs)
        answer+=max(0,eligible-(B-1))
        if B>len(cs): break
    elementary=answer
    answer=1+len(cs); upper=None; lower=None
    # Exact smooth-grid spacing; for each w choose a sufficient base x
    # so all positive costs <=w give F>1+(upper-1)/2.
    for w in range(1,max_w+1):
        up,down=normalized_grid(5,2,w)
        upper=up if upper is None else min(upper,up)
        lower=down if lower is None else max(lower,down)
        x_need=max((1//(1-lower))+1,ceil(2*upper/(upper-1)))
        cmin=((x_need-1).bit_length()+1)//2
        eligible=sum(c>=cmin for c in cs)
        t=cheap_count(1+(upper-1)/2,Q(3,2),len(cs))
        answer+=max(0,eligible-t)
        if t==len(cs): break
    return dict(elementary=elementary,exact_grid=answer,best=max(elementary,answer))


if __name__=='__main__':
    print(json.dumps(dict(identity_tests=identity_tests(),gap_tests=gap_tests(),control_sources=controls(),squarefree_pair_bounds=odd_prime_table(),prime_power_bounds=[dict(q=q,m=m,bound=prime_power(q,m)) for q in (7,11,13) for m in (10,100,1000,10000)]),indent=2))
