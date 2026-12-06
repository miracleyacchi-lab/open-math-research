from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import prod, gcd
import json
import sympy as sp

counts = Counter()
examples = {}

@lru_cache(None)
def factor(n):
    return {int(p): int(e) for p, e in sp.factorint(n).items()}

def val(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k

def ceil_div(a, b):
    return (a + b - 1) // b

def floor_log(n, b):
    k = 0
    while n >= b:
        n //= b
        k += 1
    return k

def M2(D):
    return 2*D.bit_length()+2+3*D*D

def M5(D):
    l = D.bit_length()
    return (l+1)*(l+2)

@lru_cache(None)
def trap(D):
    assert D > 1 and D % 2
    k = (D-1).bit_length()
    delta = 2*D-2**k
    assert 2 <= delta < D
    j = 1
    while 2**j*delta <= D:
        j += 1
    assert 1 <= j <= k-1 and D < 2**j*delta < 2*D
    s = k+j
    r = 2**(j+1)-1
    assert 3 <= r < 2*D and r % 2 and ceil_div(2**s,D) == r
    P = int(sp.n_order(2,D*r))
    assert 1 <= P <= D*r < 2*D*D
    return s,r,P

# Check periodic composite construction independently of forest enumeration.
for D in range(3,302,2):
    s,r,P = trap(D)
    counts['trap_moduli'] += 1
    B = 2*D.bit_length()+2
    for j in range(5):
        v = s + max(0,ceil_div(B+1-s,P))*P+j*P
        assert v > B
        # A modular check gives divisibility and parity without enormous powers.
        res = pow(2,v,2*D*r)
        c = ceil_div(res,D)
        assert c % 2 == 1 and c % r == 0
        if v <= 300000:
            a = ceil_div(2**v,D)
            assert a > r and a % r == 0 and a % 2 == 1
            counts['direct_composite_checks'] += 1
        counts['modular_composite_checks'] += 1

# Quotient composite trap with the small cofactor D rather than the full denominator.
for D in range(3,32,2):
    s,r,_=trap(D)
    for m in range(1,19):
        B=2**m+1; Dprime=B*D; ell=D.bit_length()
        if m>=s:
            ss=m+s; rr=r; K=D*r
            P=2*m*int(sp.n_order(2,K))*gcd(B,K)
            assert P<8*m*D**4
            counts['large_m_small_cofactor_traps']+=1
        else:
            ss,rr,P=trap(Dprime)
            assert Dprime<2*D**3 and P<8*D**6
            counts['small_m_small_cofactor_traps']+=1
        assert ceil_div(2**ss,Dprime)==rr and rr%2 and rr>1
        assert pow(2,P,Dprime*rr)==1
        T=m+6*ell+6
        v=ss+max(0,ceil_div(T+1-ss,P))*P
        assert v>T and Dprime*rr<2**T
        c=ceil_div(pow(2,v,2*Dprime*rr),Dprime)
        assert c%2 and c%rr==0
        counts['quotient_small_cofactor_trap_checks']+=1

# Arithmetic check of consecutive skipped five-base residues.
for D in range(2,301):
    if D%5==0: continue
    for v in range(2,25):
        c=ceil_div(5**v,D); cp=ceil_div(5**(v-1),D)
        r=D*c-5**v; rp=D*cp-5**(v-1)
        assert 0<r<D and 0<rp<D
        if c==5*cp:
            assert r==5*rp
            counts['five_remainder_scale_matches']+=1
        counts['five_remainder_checks']+=1

@lru_cache(None)
def tree(p):
    par = {}
    ch = {}
    def walk(v,pa):
        if v in par: raise ValueError('repeated ordinary label')
        assert sp.isprime(v) and v not in (2,5)
        par[v] = pa
        ff = factor(v+1)
        cc = tuple(sorted(q for q in ff if q not in (2,5)))
        if any(ff[q] != 1 for q in cc): raise ValueError('repeated ordinary factor')
        ch[v] = cc
        for u in cc: walk(u,v)
    walk(p,None)
    return par,ch

def ab(S):
    return prod((Fraction(p+1,p) for p in S),start=Fraction(1))

def all_paths(ch,p):
    if not ch[p]:
        yield [p]
    else:
        for q in ch[p]:
            for P in all_paths(ch,q):
                yield [p]+P

def test_path(beta,n,m,Q,pp,kind):
    gamma = 7-beta
    d = n if m == 0 else n-m
    assert Q == (beta**n+1 if m==0 else (beta**n+1)//(beta**m+1))
    C = Q//pp[0]
    assert C*pp[0] == Q and C%beta
    A=1; B=0; H=0
    rows=[]
    for i,p in enumerate(pp):
        q=pp[i+1] if i+1<len(pp) else 1
        assert p%2 and sp.isprime(p) and q!=beta and q!=gamma
        mult=(p+1)//q
        assert mult*q==p+1 and mult>=2 and val(mult,beta)==val(p+1,beta)
        b=val(mult,beta);D=C*(A//beta**H)
        assert A%beta**H==0 and D%beta and 0<=B<A
        assert A*p-B==pp[0]
        U=Fraction(C*B,beta**H)
        assert D*p==Fraction(Q,beta**H)+U and 0<=U<D
        rows.append((H,b,D,p,U))
        B+=A;A*=mult;H+=b
    Dstar=C*(A//beta**H)
    assert A%beta**H==0 and Dstar%beta and Q*ab(pp)==Dstar*beta**H
    ell=Dstar.bit_length(); low=2*ell+2
    assert beta**low>2*Dstar
    high=m if m else n
    assigned={}
    for H0,b,D,p,U in rows:
        assert Dstar%D==0
        for j in range(b):
            v=d-H0-j
            assert v not in assigned
            assigned[v]=(D,p,j)
            if not 1<=v<=high:continue
            y=p if j==0 else (p+1)//beta**j
            assert j==0 or (p+1)%beta**j==0
            u=U if j==0 else (U+D)/beta**j
            assert D*y==Fraction(Q,beta**(H0+j))+u
            if m:
                assert beta**v-1 < D*y < beta**v+D
                assert y==ceil_div(beta**v,D)
            else:
                assert beta**v < D*y <= beta**v+D
                assert y==beta**v//D+1
            assert (y%2==1) if j==0 else (y%2==0)
            if m and D==1:
                assert beta==2 and j>=1 and Dstar==1
                counts['quotient_D1_positions']+=1
            counts['rounding_positions']+=1
            if j:counts['skipped_positions']+=1
            if v>low:
                counts['high_positions']+=1
                if D>1 and beta==2:
                    s,r,P=trap(D)
                    assert v%P!=s%P
                if beta==2 and D==1 and m==0:
                    assert v%2==0
    assert set(assigned)==set(range(d-H+1,d+1))
    assert all(v in assigned for v in range(low+1,high+1))
    if not m:
        assert n <= (M2(Dstar) if beta==2 else M5(Dstar))
    elif Dstar>1:
        assert m <= (M2(Dstar) if beta==2 else M5(Dstar))
        Dprime=(beta**m+1)*Dstar
        # The very same path in the full numerator source.
        if beta==2:
            assert n<=M2(Dprime)
            if Dstar<20:
                assert M2(Dprime)<=M2((2**M2(Dstar)+1)*Dstar)
            if C>1:
                assert n<=m+6*ell+6+9*m*Dstar**6<=50*Dstar**8
                counts['binary_nontrivial_initial_cofactor_caps']+=1
        else:
            assert len(pp)<=ell
            assert n<=(ell+2)*(Dprime.bit_length()+1)
            assert Dprime.bit_length()<=ell+3*m+1
            assert n<=(ell+2)*(ell+3*M5(Dstar)+2)
    else:
        counts['pure_Dstar1_quotient_paths_excluded']+=1
    counts[kind+'_paths']+=1
    counts['path_rows']+=len(pp)
    if high>low:
        counts['paths_with_nonempty_high_interval']+=1
        examples.setdefault(kind+'_base'+str(beta),{'n':n,'m':m,'Dstar':Dstar,'path':pp})
    return Dstar

def root_options(Q):
    roots=[]
    for p,k in factor(Q).items():
        if p in (2,5) or k!=1:continue
        try:par,ch=tree(p)
        except ValueError:continue
        if len(par)>20 or ab(par)>=2:continue
        roots.append(p)
    return roots

for beta in (2,5):
    for n in range(1,31):
        Q=beta**n+1
        counts['full_inputs']+=1
        for p in root_options(Q):
            par,ch=tree(p)
            for P in all_paths(ch,p):test_path(beta,n,0,Q,P,'full')
        for m in range(1,n//3+1):
            if n%m or n//m%2==0:continue
            d=n-m;Q=(beta**n+1)//(beta**m+1)
            counts['quotient_inputs']+=1
            roots=root_options(Q)
            for p in roots:
                par,ch=tree(p)
                for P in all_paths(ch,p):test_path(beta,n,m,Q,P,'quotient')
            # Pair-to-path bridge: every disjoint root subset, no H2 claim.
            for k in range(1,len(roots)+1):
                for rr in combinations(roots,k):
                    par={};ch={};S=set()
                    for p in rr:
                        pp,cc=tree(p)
                        if S.intersection(pp):break
                        S.update(pp);par.update(pp);ch.update(cc)
                    else:
                        if len(S)>16 or ab(S)>=2:continue
                        paths={}
                        for p in S:
                            u=p;P=[]
                            while u is not None:P.append(u);u=par[u]
                            paths[p]=list(reversed(P))
                        b={p:val(p+1,beta) for p in S}
                        c={p:val(p+1,7-beta) for p in S}
                        M={p:prod(u+1 for u in S if p in paths[u])//prod(u for u in S if p in paths[u] and u!=p) for p in S}
                        t={p:sum(b[u] for u in paths[p]) for p in S}
                        K=prod(beta**b[p]*(7-beta)**c[p] for p in S)
                        for v,w in combinations(sorted(S),2):
                            if v in paths[w] or w in paths[v]:continue
                            L=max(0,d-floor_log(min(beta**t[v]*M[v],beta**t[w]*M[w]),beta))
                            C0=set(paths[v]).intersection(paths[w]);Hc=sum(b[p] for p in C0)
                            assert K < beta**(Hc+23*L+34)
                            # Extend the common path via v, selecting a terminal descendant.
                            P=paths[v]
                            while ch[P[-1]]:P=P+[ch[P[-1]][0]]
                            Dstar=test_path(beta,n,m,Q,P,'bridge')
                            assert Dstar>1 and Dstar<beta**(24*L+35)
                            counts['pair_bridge_checks']+=1

# Three known exact E balances (outside the target H2).
for a,e in ((2,1),(6,1),(18,4)):
    S=set(); local=[]
    for beta,n in ((2,a),(5,e)):
        Q=beta**n+1
        for p in factor(Q):
            if p in (2,5): continue
            par,ch=tree(p)
            assert not S.intersection(par)
            S.update(par)
            for P in all_paths(ch,p): local.append((beta,n,Q,P))
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in S)==2**(a+1)*5**e*prod(S)
    for beta,n,Q,P in local:test_path(beta,n,0,Q,P,'known_E')
    counts['known_exact_E_controls']+=1

# Independently check exact rounding on arbitrary integers (not prime forests).
# Construct rows from a starting odd integer Q/C and choose a valid odd child,
# including composite ones; these controls verify only the affine arithmetic.
for beta in (2,5):
    for n in range(3,30):
        for m in range(0,n//3+1):
            if m and (n%m or n//m%2==0):continue
            Q=(beta**n+1)//(beta**m+1) if m else beta**n+1
            d=n-m
            for p,k in factor(Q).items():
                if p in (2,5):continue
                C=Q//p;A=1;B=0;H=0;v=p
                while v>1 and v%2 and v not in (2,5):
                    b=val(v+1,beta);D=C*(A//beta**H)
                    U=Fraction(C*B,beta**H)
                    for j in range(b):
                        z=d-H-j
                        if 1<=z<=(m if m else n):
                            y=v if j==0 else (v+1)//beta**j
                            assert y==(ceil_div(beta**z,D) if m else beta**z//D+1)
                            counts['independent_rounding_controls']+=1
                    child=(v+1)//(2**val(v+1,2)*5**val(v+1,5))
                    if child==1:break
                    assert child<v
                    B+=A;A*=((v+1)//child);H+=b;v=child
                    counts['synthetic_row_steps']+=1

print(json.dumps({'status':'PASS','scope':'local prime-tree subsets and paths, not H2 solutions; synthetic composite labels in independent arithmetic only','counts':dict(sorted(counts.items())),'examples':examples},indent=2,sort_keys=True))
