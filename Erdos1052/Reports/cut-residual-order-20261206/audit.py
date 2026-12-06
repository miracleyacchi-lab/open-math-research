"""Exact integer/Fraction regression for cut residuals (not a proof by tests)."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product, combinations
from math import gcd, prod
import json
import random
import sympy as sp

counts = Counter()


def val(a, p):
    k = 0
    while a % p == 0:
        a //= p
        k += 1
    return k


def flog(a, b):
    k = 0
    while a >= b:
        a //= b
        k += 1
    return k


def clog(a, b):
    k = flog(a, b)
    return k + (a != b**k)


def powerset(seq):
    for k in range(len(seq) + 1):
        yield from combinations(seq, k)


# Independent of any forest model: a finite, exact Dirichlet certificate.
def gcd_check(beta, n, v, u, B):
    assert 1 <= v <= n and 1 < u < beta**v and gcd(beta, u) == 1
    G = gcd(beta**n + 1, beta**v + u)
    # Residue-box witness (not floating-point approximation).
    buckets = {}
    for j in range(B + 1):
        r = (j*v) % n
        slot = (B*r)//n
        if slot in buckets:
            old, ro = buckets[slot]
            h = j-old
            k = (h*v-(r-ro))//n
            rr = h*v-k*n
            break
        buckets[slot] = (j,r)
    else:
        raise AssertionError('pigeonhole')
    assert 1 <= h <= B and B*abs(rr) <= n
    z = beta**max(rr,0) - (-1)**(h+k)*u**h*beta**max(-rr,0)
    assert z and z % G == 0
    assert G**B <= beta**(B+n)*u**(B*B)
    # An integer-only, weaker consequence of the optimized real-log bound.
    assert max(0,flog(G,beta)-1)**2 <= 9*n*clog(u,beta)
    counts['dirichlet_gcd_certificates'] += 1
    return G

rng = random.Random(1052)
for beta in (2,5):
    for n in range(2,81):
        for v in sorted({1, max(1,n//3), max(1,n//2), n-1, n}):
            us = {2,3,7,11, max(2,beta**v//2), beta**v-1}
            us.update(rng.randrange(1,beta**v) for _ in range(3))
            for u in sorted(us):
                if 1 < u < beta**v and gcd(u,beta) == 1:
                    for B in (1,2,3,5,8,13):
                        gcd_check(beta,n,v,u,B)
    # Large n, fixed small residuals. Only arithmetic, not prime forests.
    for n in (160,320,640,1280):
        for v in (1, n//3, n//2, n-1,n):
            for u in (2,3,7,11,19):
                if not (1 < u < beta**v and gcd(u,beta) == 1):
                    continue
                G = gcd_check(beta,n,v,u,31)
                if u**81 <= beta**n:
                    assert G**3 < beta**(n+3)
                    assert ((beta**n+1)//G)**3 > beta**(2*n-3)
                    counts['large_arithmetic_dominant_root_controls'] += 1
    for n in range(2,121):
        for v in range(1,n):
            g = gcd(n,v)
            expected = beta**g+1 if n//g%2 and v//g%2 else gcd(beta+1,beta-1)
            actual = gcd(beta**n+1,beta**v+1)
            assert actual == expected
            assert max(0,actual-1)**3 <= beta**n
            counts['unit_residual_gcd_controls'] += 1

@lru_cache(None)
def fac(a):
    return {int(p):int(e) for p,e in sp.factorint(a).items()}


def source(beta,n):
    gamma=7-beta
    Q=beta**n+1
    par={}; ch={}; roots=[]
    def walk(p,parent):
        if p in par:
            raise ValueError('ordinary supply repeated')
        assert sp.isprime(p) and p not in (2,5)
        par[p]=parent
        f=fac(p+1)
        kids=tuple(sorted(q for q in f if q not in (2,5)))
        if any(f[q]!=1 for q in kids):
            raise ValueError('ordinary square')
        ch[p]=kids
        for q in kids:walk(q,p)
    for p,k in sorted(fac(Q).items()):
        if p in (2,5):continue
        if k!=1:raise ValueError('ordinary root square')
        roots.append(p);walk(p,None)
    S=set(par)
    F=prod((Fraction(p+1,p) for p in S),start=Fraction(1))
    H=sum(val(p+1,beta) for p in S)
    if H>=n or Fraction(Q,beta**n)*F>=2 or len(S)>16:
        raise ValueError('outside local hypotheses')
    return tuple(roots),par,ch


def ideals(roots,ch):
    @lru_cache(None)
    def one(p):
        return (frozenset(),)+tuple(frozenset({p}).union(*a) for a in product(*(one(q) for q in ch[p])))
    return tuple(frozenset().union(*a) for a in product(*(one(p) for p in roots)))


def order_at_source(p,beta,n):
    return min(int(d) for d in sp.divisors(2*n) if pow(beta,int(d),p)==1)


def audit_source(beta,n,roots,par,ch):
    gamma=7-beta;Q=beta**n+1;c=val(Q,gamma)
    S=set(par);H=sum(val(p+1,beta) for p in S)
    b={p:val(p+1,beta) for p in S};w={p:val(p+1,gamma) for p in S}
    records={}; byH=defaultdict(set)
    for A in ideals(roots,ch):
        assert all(par[p] is None or par[p] in A for p in A)
        I=S-A;RI=prod(p for p in I if par[p] not in I)
        h=sum(b[p] for p in A);s=c+sum(w[p] for p in A)
        M=gamma**s*RI;v=n-h;u=M-beta**v
        F=prod((Fraction(p+1,p) for p in A),start=Fraction(1))
        assert Q*F==beta**h*M
        assert 1<=u<beta**v and gcd(u,beta)==1
        C=gamma**c*prod(p for p in roots if p not in A)
        assert gcd(Q,M)==C
        assert u not in byH[h];byH[h].add(u)
        if u==1:
            if A:
                assert beta==2 and v<n
                assert (C-1)**3<=beta**n
                r2,pa2,_=source(beta,v)
                assert set(pa2)==I
                counts['nonempty_exact_reconstructions']+=1
            else: assert h==0 and M==Q
        else:
            gcd_check(beta,n,v,u,5)
        if beta==5 and A:assert u%4==3
        records[A]=(h,s,M,u)
        counts['actual_local_cut_identities']+=1
    assert len(records)==len(ideals(roots,ch))
    # Group by common modulus and residual; exact integer spacing.
    mods=[(gamma**t,lambda A,t=t:records[A][1]>=t) for t in range(1,max((r[1] for r in records.values()),default=0)+1)]
    mods.extend((p,lambda A,p=p:p not in A) for p in roots)
    for mod,keep in mods:
        o=int(sp.n_order(beta,mod))
        groups=defaultdict(list)
        for A,(h,s,M,u) in records.items():
            if keep(A):
                assert M%mod==0
                groups[u].append(h)
        for u,hs in groups.items():
            hs.sort()
            assert len(hs)<=1+H//o
            assert len(hs)==len(set(hs))
            for x,y in zip(hs,hs[1:]):
                assert (y-x)%o==0 and y>x
                counts['actual_residual_spacing_pairs']+=1
            counts['actual_protected_residual_classes']+=1
    # Toggling any subset of available frontier vertices. Protect gamma^s
    # and, separately, one untoggled ordinary frontier label when feasible.
    for A0,(h0,s0,M0,u0) in records.items():
        frontier=tuple(sorted(p for p in S-A0 if par[p] is None or par[p] in A0))
        if not frontier or len(frontier)>7:continue
        opts=[frontier]
        if len(frontier)>=2:opts.append(frontier[:-1])
        for B in opts:
            As=[A0.union(J) for J in powerset(B)];r=len(B);N=2**r
            vals=[records[A][3] for A in As]
            HB=sum(b[p] for p in B);U=records[A0.union(B)][3]
            upper=U*prod(1+beta**b[p] for p in B)
            assert sum(vals)<=upper
            modlist=[gamma**s0] if s0 else []
            if B!=frontier and frontier[-1]<100000:modlist.append(frontier[-1])
            # No modulus: ord=1 gives the always-valid height multiplicity.
            modlist.append(1)
            for mod in modlist:
                o=int(sp.n_order(beta,mod)) if mod>1 else 1
                mult=1+HB//o
                assert all(records[A][2]%mod==0 for A in As)
                assert max(Counter(vals).values())<=mult
                assert 2*mult*sum(vals)>=N*(N+1)
                assert 2*mult*upper>=N*(N+1)
                counts['actual_toggle_inequalities']+=1
    # Every path prefix is an ideal, including nonterminal prefixes.
    P={}
    for p in sorted(S):
        path={p};q=par[p]
        while q is not None:path.add(q);q=par[q]
        A=frozenset(path);P[p]=A
        T=set()
        # Intrinsic descendant mass, computed recursively without using P.
        todo=[p]
        while todo:
            q=todo.pop();T.add(q);todo.extend(ch[q])
        M=prod(beta**b[q]*gamma**w[q] for q in T)
        h,s,_,u=records[A]
        for L in range(9):
            if beta**(h+L)*M>=beta**n:
                assert u<10*beta**L
                counts['actual_near_tight_residual_bounds']+=1
    prim=[p for p in roots if order_at_source(p,beta,n)==2*n]
    for K in (1,3,7,15,31,63,100):
        small=[p for p,A in P.items() if records[A][3]<=K]
        if n>=9 and K**81<=beta**n:
            rootset=set()
            for p in small:
                q=p
                while par[q] is not None:q=par[q]
                rootset.add(q);assert q**3>beta**(2*n-3)
            assert len(rootset)<=1
            if small:counts['actual_dominant_root_nonempty_controls']+=1
            counts['actual_dominant_root_checks']+=1
        for p in prim:
            outside=[records[P[q]][3] for q in small if p not in P[q]]
            assert len(outside)==len(set(outside)) and 1 not in outside
            assert len(outside)<=max(0,K-1)
            counts['actual_primitive_root_protected_checks']+=1
        if len(prim)>=2:
            assert len(small)<=2*max(0,K-1)
            counts['actual_two_primitive_root_checks']+=1
        if beta==5:
            s0=clog(H+1,2)+2
            late=[records[P[p]][3] for p in small if records[P[p]][1]>=s0]
            assert len(late)==len(set(late)) and len(late)<=(K+1)//4
            for q in S:
                ss=[p for p in P[q] if records[P[p]][3]<=K]
                assert len(ss)<=clog(H+1,2)+(K+1)//4
                counts['actual_five_path_count_checks']+=1
            counts['actual_five_global_late_checks']+=1
    counts['admitted_local_sources']+=1

for beta in (2,5):
    for n in range(1,37):
        try:r,pa,ch=source(beta,n)
        except ValueError:continue
        audit_source(beta,n,r,pa,ch)
for a,e in ((2,1),(6,1),(18,4)):
    P=set()
    for beta,n in ((2,a),(5,e)):
        r,pa,ch=source(beta,n)
        assert not P.intersection(pa);P.update(pa)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    counts['known_E_controls_outside_H2']+=1

# Independent exact capacity / sum calculation for synthetic sorted lists.
for N in range(1,257):
    for mult in range(1,33):
        seq=[(j+mult-1)//mult for j in range(1,N+1)]
        assert 2*mult*sum(seq)>=N*(N+1)
        counts['integer_capacity_controls']+=1

for name in ('actual_dominant_root_nonempty_controls','actual_two_primitive_root_checks','actual_residual_spacing_pairs'):
    counts[name]+=0
print(json.dumps({'status':'PASS','scope':'Exact integer/Fraction arithmetic and locally admissible complete forests; finite controls, not proof by computation and not H2 solutions.','counts':dict(sorted(counts.items()))},indent=2))
