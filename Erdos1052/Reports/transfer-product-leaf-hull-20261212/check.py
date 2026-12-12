from fractions import Fraction as F
from math import prod, lcm
from itertools import product
from sympy import factorint, divisors, n_order, isprime
import json

counts = dict(known_upn=0, actual_sources=0, actual_quotients=0,
              actual_positive_quotients=0, actual_large_cases=0,
              actual_hulls=0, ratio_profiles=0, ratio_above_one=0,
              ratio_below_one=0, geometric_profiles=0,
              first_crossing=0, boundary_group=0,
              path_telescope=0, synthetic_forests=0)

# Actual UPN controls, with ordinary 5 allowed when its exponent is one.
for n in (6,60,90,87360,146361946186458562560000):
    ex = {int(p):int(e) for p,e in factorint(n).items()}
    assert prod(p**e+1 for p,e in ex.items()) == 2*n
    counts['known_upn'] += 1
    a=ex[2]
    R={p for p,e in ex.items() if p>2 and e>=2}
    P={p for p,e in ex.items() if p>2 and e==1}
    child={p:{q for q in P if (p+1)%q==0} for p in P}
    roots={p for p in P if (2**a+1)%p==0}
    def tree(p):
        return {p}.union(*(tree(q) for q in child[p]))
    def forest(Q):
        return set().union(*(tree(p) for p in roots if Q%p==0))
    def charge(Q,S):
        return prod(q**int(factorint(Q).get(q,0)+sum(factorint(p+1).get(q,0) for p in S)) for q in R)
    def abund(S):
        return prod((F(p+1,p) for p in S),start=F(1))
    D=forest(2**a+1); M=charge(2**a+1,D)
    H=sum(int(factorint(p+1).get(2,0)) for p in D)
    assert (2**a+1)*abund(D)==2**H*M
    counts['actual_sources']+=1
    for g0 in divisors(a):
        g=int(g0)
        if g>=a or (a//g)%2==0:continue
        Q=(2**a+1)//(2**g+1)
        C=forest(2**g+1); S=forest(Q)
        assert C.isdisjoint(S) and C|S==D
        d=charge(Q,S); HS=sum(int(factorint(p+1).get(2,0)) for p in S)
        assert M%d==0 and Q*abund(S)==2**HS*d
        assert abund(S)==F(d)*F(2)**(HS-a+g)*(1+F(1,2**g))/(1+F(1,2**a))
        counts['actual_quotients']+=1
        if d>1:counts['actual_positive_quotients']+=1
        if a>=8 and 2**a>=16*M*M:
            assert S and d>1 and abund(S)-1>F(1,8*M*M)
    if a>=8 and 2**a>=16*M*M:
        counts['actual_large_cases']+=1
        B=128*M*M*len(divisors(M))
        A=[r for r in roots if any(not child[q] and q<=B for q in tree(r))]
        assert A and a==lcm(*(int(n_order(2,r))//2 for r in A))
        counts['actual_hulls']+=1

# Independent exact rational tests of the phase gap, not UPN candidates.
for d in range(3,102,2):
    for z in range(1,d.bit_length()+2):
        alpha=F(d,2**z)
        for g in range(1,19):
            for t in (3,5,7,11,15,21):
                a=g*t
                if 2**a<16*d*d:continue
                f=alpha*(1+F(1,2**g))/(1+F(1,2**a))
                if not 1<f<2:continue
                assert F(1,2)<alpha<2 and alpha!=1
                if alpha>1:
                    assert f-1>F(1,2*d)
                    counts['ratio_above_one']+=1
                else:
                    assert 2**g<d and alpha*(1+F(1,2**g))-1>F(1,2*d*d)
                    counts['ratio_below_one']+=1
                assert f-1>F(1,8*d*d)
                counts['ratio_profiles']+=1

# Smooth leaf tail for all odd divisors of a moving integer M.
for M in range(1,202,2):
    ds=[int(d) for d in divisors(M)]
    for B in (4,10,33,128,1000):
        total=F(0)
        for d in ds:
            h=1
            while 2**h*d<=B+1:h+=1
            total+=F(2,2**h*d)  # infinite geometric tail exactly
        assert total<F(2*len(ds),B+1)
        counts['geometric_profiles']+=1

# Synthetic upward trees, using odd integer labels; no primality claim.
# Check path telescoping and first-crossing grouping identity exactly.
for seeds in ((3,7,11),(5,13,17),(7,19,31)):
    for ms in product((2,4,10,14),repeat=3):
        q1,q2,q3=seeds
        r=ms[0]*q1*q2-1
        s=ms[1]*r*q3-1
        t=ms[2]*s-1
        if len({q1,q2,q3,r,s,t})!=6:continue
        parent={q1:r,q2:r,q3:s,r:s,s:t}
        P=set(parent)|{t}
        counts['synthetic_forests']+=1
        def path_weight(q,p):
            A=1; x=q; ff=F(q+1,q)
            while x!=p:
                y=parent[x]; assert (y+1)%x==0
                A*=(y+1)//x; x=y;ff*=F(y+1,y)
            w=F(A,p)
            assert w==ff/F(q+1) and F(1,q)<=w<=F(1,q-1)
            counts['path_telescope']+=1
            return w
        for B in sorted(P):
            groups={}
            direct=F(0)
            for q in sorted(P):
                if q>B:continue
                x=q
                while x in parent and parent[x]<=B:x=parent[x]
                if x not in parent:continue
                p=parent[x];assert x<=B<p
                w=path_weight(q,p)
                direct+=w;groups.setdefault((x,p),[]).append(q)
                counts['first_crossing']+=1
            group=F(0)
            for (r,p),qs in groups.items():
                group+=F(p+1,p)*sum((path_weight(q,r) for q in qs),F(0))
                counts['boundary_group']+=1
            assert direct==group
print(json.dumps(counts,sort_keys=True))
