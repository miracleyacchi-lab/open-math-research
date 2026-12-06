from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, prod
import json
import sympy as sp

counts = Counter()
def val(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k

def triple(beta, D, k, x, y, z, b, c, v):
    assert 0 <= b <= v and c >= 0
    assert D + x == beta**b * y
    assert k*D + y == beta**c * z
    assert gcd(D, x) == gcd(k*D, y) == 1
    assert (beta**v + x) % D == 0
    diff = k*x-y
    assert k*beta**b*y-beta**c*z == diff
    if diff:
        assert diff % beta**min(b,c) == 0
        assert D < max(F(y), F(z,k))*abs(diff)
        assert D < k*max(x,y,z)**2
        assert D < k*x*y*y*z
        counts['nonzero_residual_triples'] += 1
    else:
        assert k == x == y == 1 and beta == 2 and D in (1,3)
        counts['zero_residual_exceptions'] += 1
    if D >= 2*max(x,y,z)**2 and D > 3:
        assert k*D > F(D*D,max(x,y,z)**2)
        counts['quadratic_growth_controls'] += 1
    counts['triple_checks'] += 1

# Relaxed states, not asserted to be prime paths. Each satisfies the
# exact congruence and coprimalities used in the two-row proof.
for beta in (2,5):
    for D in range(1,301):
        if gcd(D,beta)>1 or (beta==5 and D%2): continue
        for v in range(1,41):
            x=(-pow(beta,v,D))%D or D
            b=val(D+x,beta); y=(D+x)//beta**b
            if b>v: continue
            for k in range(1,31):
                if gcd(k,beta)>1 or (beta==5 and k%2): continue
                if gcd(k*D,y)>1: continue
                c=val(k*D+y,beta); z=(k*D+y)//beta**c
                triple(beta,D,k,x,y,z,b,c,v)

@lru_cache(None)
def factors(n):
    return {int(p):int(e) for p,e in sp.factorint(n).items()}

@lru_cache(None)
def tree(p):
    children={}
    def visit(v):
        if v in children: raise ValueError('reused vertex')
        ff=factors(v+1)
        cs=tuple(q for q in ff if q not in (2,5))
        if any(ff[q]!=1 for q in cs): raise ValueError('repeated child')
        children[v]=cs
        for q in cs: visit(q)
    visit(p)
    return children

def abundance(S): return prod((F(p+1,p) for p in S),start=F(1))

def paths(p,ch):
    if not ch[p]: yield (p,)
    else:
        for q in ch[p]:
            for P in paths(q,ch): yield (p,)+P

def check(beta,n,p,ch):
    gamma=7-beta
    if abundance(ch)>=2 or sum(val(v+1,beta) for v in ch)>=n: return
    counts['admitted_local_trees']+=1
    @lru_cache(None)
    def mass(v):
        return beta**val(v+1,beta)*gamma**val(v+1,gamma)*prod(mass(q) for q in ch[v])
    for P in paths(p,ch):
        D=(beta**n+1)//p; H=0; u=1; Ds=[D]; us=[u]; bs=[]; ks=[]; Es=[]
        A=[]
        for i,v in enumerate(P):
            assert D*v==beta**(n-H)+u and 1<=u<=D and gcd(D,u)==1
            b=val(v+1,beta); child=P[i+1] if i+1<len(P) else 1
            k=(v+1)//(beta**b*child); assert beta**b*k*child==v+1
            H+=b; D*=k; u,rem=divmod(Ds[-1]+u,beta**b); assert rem==0
            assert D*child==beta**(n-H)+u and 1<=u<=D and gcd(D,u)==1
            A.append(v)
            assert u==beta**(n-H)*((1+F(1,beta**n))*abundance(A)-1)
            E=max(F(1),F(beta**(n-H),mass(v)))
            assert u<10*E
            Ds.append(D);us.append(u);bs.append(b);ks.append(k);Es.append(E)
            counts['local_rows']+=1
        counts['local_paths']+=1
        product=F(1)
        for i in range(len(P)-1):
            triple(beta,Ds[i],ks[i],*us[i:i+3],bs[i],bs[i+1],n-sum(bs[:i]))
            counts['prime_path_triples']+=1
            if i:
                assert Ds[i]<=100*ks[i]*max(Es[i-1:i+2])**2
                product*=max(F(1),F(Ds[i],10000*ks[i]))
                counts['deficit_checks']+=1
        assert product<=prod(E**4 for E in Es)
        counts['aggregate_checks']+=1
        # Boundary telescoping, including zero own-charge steps.
        HH=[0]
        for b in bs: HH.append(HH[-1]+b)
        for i in range(len(us)):
            for j in range(i+1,len(us)):
                assert beta**(HH[j]-HH[i])*us[j]-us[i]==sum(beta**(HH[t]-HH[i])*Ds[t] for t in range(i,j))
                assert Ds[i] < beta**(HH[j]-HH[i])*us[j]
                counts['boundary_spacing_checks']+=1
        for L in range(5):
            K=10*beta**L; r=0; last=None
            selected=[i for i,E in enumerate(Es) if E<=beta**L]
            for i,j in zip(selected,selected[1:]):
                assert Ds[i+1]<K*beta**(HH[j+1]-HH[i+1])
                counts['selected_spacing_checks']+=1
            kap=(K-1).bit_length()
            if beta==5:
                h=max(0,len(selected)-kap)
                assert 5**(2*n)>2**(h*(h+1))
                counts['five_cardinality_checks']+=1
                if h: counts['nontrivial_actual_five_counts']+=1
            else:
                for T in (3,7,31,127,1024,max(3,2*K)):
                    low=sum(b for b,D0 in zip(bs,Ds) if D0<=T)
                    assert low<=3*T*T+2*T.bit_length()+2
                    high=[i for i in selected if Ds[i]>T]
                    if T>K and len(high)>1:
                        assert T**(len(high)-1)<K**(len(high)-1)*2**n
                    counts['binary_threshold_checks']+=1
            for i in range(1,len(P)-1):
                if Ds[i]>=2*K*K and max(Es[i-1:i+2])<=beta**L:
                    assert Ds[i+1]*K*K>Ds[i]**2
                    if last is not None: assert Ds[i]>=last
                    last=Ds[i+1]; r+=1
            if r:
                assert Ds[-1]>K*K*2**(2**r)
                counts['actual_high_near_tight_runs']+=1
            counts['near_tight_level_checks']+=1

for beta in (2,5):
    for n in range(1,31):
        for p in factors(beta**n+1):
            if p in (2,5): continue
            try: ch=tree(p)
            except ValueError: continue
            check(beta,n,p,ch)

# Independent quadratic iteration controls, including huge integers.
for K in range(1,51):
    for r in range(1,8):
        D=2*K*K
        for i in range(r):
            k=D//(K*K)+1; D*=k
        assert D>K*K*2**(2**r)
        counts['iteration_checks']+=1
# Check cardinality constants on relaxed spacing profiles, not prime paths.
for K in (10,50,250,1250,6250,10**6):
    kap=(K-1).bit_length()
    for s in range(1,101):
        n=1
        for j in range(1,s):
            h=0
            while K*5**h<=2**(j+1): h+=1
            n+=h
        h=max(0,s-kap)
        assert 5**(2*n)>2**(h*(h+1))
        counts['synthetic_five_count_checks']+=1
# Verify known E controls separately; they are outside original H2.
for a,e in ((2,1),(6,1),(18,4)):
    P=set()
    for beta,n in ((2,a),(5,e)):
        for root,k in factors(beta**n+1).items():
            if root in (2,5): continue
            assert k==1
            ch=tree(root)
            assert not P.intersection(ch)
            P.update(ch)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    counts['known_E_controls']+=1
counts['actual_high_near_tight_runs']+=0
counts['nontrivial_actual_five_counts']+=0
print(json.dumps({'status':'PASS','scope':'Relaxed arithmetic states and complete local prime trees from source factors through n=30; not H2 solutions or a universal proof.','counts':dict(sorted(counts.items()))},indent=2))
