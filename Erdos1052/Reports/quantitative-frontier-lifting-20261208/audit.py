"""Exact arithmetic regressions, not a proof by finite testing.
Artificial polynomials encode a single numerical identity, not actual truncations.
"""
from collections import Counter
from math import gcd, prod
import json
import random
import sympy as sp

X = sp.Symbol('X')
rng = random.Random(105220261208)
counts = Counter()

def poly(f):
    return sp.Poly(f, X, domain=sp.ZZ)

def norm(f):
    return sum(abs(int(c)) for c in f.all_coeffs())

def at(f, x):
    return int(f.eval(x))

def ceil_log(n, b):
    assert n >= 1
    k, z = 0, 1
    while z < n:
        k, z = k+1, z*b
    return k

def vp(n, p):
    assert n != 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k

def constants(P, Q, beta):
    d = max(P.degree(), Q.degree())
    K = (2+norm(P))**d
    K1 = (d+1)*(K+1)**(d+1)
    A = max(2, 4**d, (2*K1*K)**d)
    M0 = max(2, (2+norm(Q))**d, norm(Q), abs(int(P.resultant(Q))))
    L0, LA, V = ceil_log(M0, beta), ceil_log(A, beta), ceil_log(K, beta)
    return d, K, K1, A, M0, L0, LA, V

def row(P, F, D, x, p, m, d, K, K1, A):
    assert F.LC() == 1 and at(F,0) > 0 and at(F,x) == D*p
    M = max(2, norm(F), D)
    H = P.gcd(F+poly(D))
    R, G = P.exquo(H), (F+poly(D)).exquo(H)
    Dn = gcd(D*at(R,x), at(G,x))
    z = abs(int(R.resultant(G)))
    assert z > 0 and (D*z) % Dn == 0
    assert H.LC() == G.LC() == 1 and at(H,0)>0 and at(G,0)>0
    assert at(H,x)*Dn == D*m and gcd(at(P,x),p+1)==m
    assert at(G,x)*m == Dn*(p+1)
    assert norm(H) <= K and norm(R) <= K and norm(G) <= 2*K1*M
    assert max(2,norm(G),Dn) <= A*M**(d+1)
    counts['row_gcd_resultant_bounds'] += 1
    return H,G,Dn

def values(par, mult):
    p=[0]*len(par)
    for i in range(len(par)-1,-1,-1):
        p[i]=mult[i]*prod(p[j] for j in range(i+1,len(par)) if par[j]==i)-1
        assert p[i]>=3
    return p

def path_test(beta,g,m,C,P,Q):
    x=beta**g
    p=values([-1]+list(range(len(m)-1)),m)
    assert P.LC()==Q.LC()==1 and at(P,0)==0 and at(Q,0)>0
    assert P.gcd(Q).degree()==0
    assert at(P,x)==C*prod(m) and at(Q,x)==C*p[0]
    assert gcd(at(P,x),at(Q,x))==C
    d,K,K1,A,M0,L0,LA,V=constants(P,Q,beta)
    F,D=Q,C
    Hprod=poly(1)
    for i,mi in enumerate(m):
        H,F,D=row(P,F,D,x,p[i],mi,d,K,K1,A)
        Hprod*=H
        assert at(F,x)==D*(p[i+1] if i+1<len(m) else 1)
        assert ceil_log(max(2,norm(F),D),beta)<=(L0+LA)*(d+1)**(i+1)
        counts['path_height_recurrences']+=1
    assert at(P,x)==D*at(Hprod,x) and Hprod.degree()<=d and at(Hprod,0)>0
    if g>V:
        assert vp(at(P,x),beta)==vp(D,beta)+vp(at(Hprod,0),beta)
    assert g<=(L0+LA+d*V+1)*(d+1)**len(m)
    counts['path_controls']+=1

def factors(f):
    c,ls=sp.factor_list(f)
    assert c==1
    return [a for a,e in ls for _ in range(e)]

def forest_test(beta,g,par,m,C,P,Q,kind):
    x=beta**g
    p=values(par,m)
    assert all(sp.isprime(v) and v not in (2,5) for v in p)
    assert len(set(p))==len(p)
    roots=[i for i,j in enumerate(par) if j<0]
    assert at(Q,x)==C*prod(p[i] for i in roots) and at(P,x)==C*prod(m)
    assert gcd(at(P,x),at(Q,x))==C and P.gcd(Q).degree()==0
    d,K,K1,A,M0,L0,LA,V=constants(P,Q,beta)
    lift={}
    def assign(G,Dn,children,depth):
        fs=factors(G)
        used=set()
        hits=[[i for i in children if at(J,x)%p[i]==0] for J in fs]
        for J,hit in zip(fs,hits):
            if len(hit)>=2:
                assert at(J,x)%(p[hit[0]]*p[hit[1]])==0
                counts['verified_split_witnesses']+=1
                return False
        for i in children:
            j=next(j for j,hit in enumerate(hits) if i in hit)
            assert j not in used
            used.add(j)
            J=fs[j]; Di=at(J,x)//p[i]
            assert Di>=1 and Dn%Di==0 and at(J,0)>0
            lift[i]=(J,Di,depth)
        assert prod(at(J,x)//p[hits[j][0]] if j in used else at(J,x) for j,J in enumerate(fs))==Dn
        return True
    counts[kind+'_forest_controls']+=1
    if not assign(Q,C,roots,0):
        return
    degree_H=0; hs=Counter(); maxdep=0; sumdn=0
    for v in range(len(par)):
        F,D,dep=lift[v]; maxdep=max(maxdep,dep+1)
        hs[dep]+=F.degree()
        assert ceil_log(max(2,norm(F),D),beta)<=(L0+LA)*(d+1)**dep
        H,G,Dn=row(P,F,D,x,p[v],m[v],d,K,K1,A)
        degree_H+=H.degree();sumdn+=ceil_log(Dn,beta)
        ch=[i for i,j in enumerate(par) if j==v]
        assert at(G,x)==Dn*prod(p[i] for i in ch)
        if not assign(G,Dn,ch,dep+1):
            return
        assert sum(lift[i][0].degree() for i in ch)<=F.degree()-H.degree()
        counts['successful_child_allocations']+=1
    assert degree_H<=d and all(v<=d for v in hs.values())
    assert len(par)<=d*maxdep
    if g>V: assert g<=L0+d*V+sumdn
    assert g<=(L0+LA+d*V+1)*(1+d*maxdep)*(d+1)**maxdep
    counts['fully_lifted_forests']+=1
    if any(par.count(i)>=2 for i in range(len(par))):
        counts['fully_lifted_branching_forests']+=1

def artificial(beta,g,par,m,C):
    x=beta**g;p=values(par,m)
    q=C*prod(p[i] for i,j in enumerate(par) if j<0);n=C*prod(m)
    ds=[d for d in range(2,7) if x**d<q and n%x==0]
    if not ds:return None
    d=rng.choice(ds)
    P=poly(X**d+((n-x**d)//x)*X);Q=poly(X**d+q-x**d)
    if P.gcd(Q).degree()>0:return None
    return P,Q

# Synthetic integer paths: labels need not be prime, all are coprime to 10.
for _ in range(240):
    r=rng.randint(1,15); beta=rng.choice([2,5]);g=rng.randint(1,9)
    m=[2**rng.randint(1,5)*5**rng.randint(1,4) for _ in range(r)]
    C=2**rng.randint(0,2)*5**rng.randint(0,2)
    t=artificial(beta,g,[-1]+list(range(r-1)),m,C)
    if t:path_test(beta,g,m,C,*t)

# Genuine cuts of three known exact E, with artificial P,Q only.
for a,e,ls in [(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])]:
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in ls)==2**(a+1)*5**e*prod(ls)
    counts['known_E']+=1
    for beta,source in [(2,2**a+1),(5,5**e+1)]:
        forest=[];par=[]
        def visit(p,parent):
            i=len(forest);forest.append(p);par.append(parent)
            for q in ls:
                if (p+1)%q==0:visit(q,i)
        for p in ls:
            if source%p==0:visit(p,-1)
        for mask in range(1,1<<len(forest)):
            I=[i for i in range(len(forest)) if mask>>i&1]
            if any(par[i]>=0 and par[i] not in I for i in I):continue
            pp=[I.index(par[i]) if par[i]>=0 else -1 for i in I]
            m=[(forest[i]+1)//prod(forest[j] for j in I if par[j]==i) for i in I]
            C=source//prod(forest[i] for i in I if par[i]<0)
            assert values(pp,m)==[forest[i] for i in I]
            counts['genuine_nonempty_cuts']+=1
            t=artificial(beta,1,pp,m,C)
            if not t:continue
            forest_test(beta,1,pp,m,C,*t,'genuine')
            if pp==[-1]+list(range(len(pp)-1)):
                path_test(beta,1,m,C,*t)

# Synthetic prime forks constructed to have an exact two-linear-factor lift.
leaves=sorted({2**h*5**w-1 for h in range(1,9) for w in range(1,5)
               if sp.isprime(2**h*5**w-1) and 2**h*5**w-1>5})
for _ in range(160):
    p,q=rng.sample(leaves,2)
    root=2*p*q-1
    if not sp.isprime(root):continue
    x=5; C=1; m=[2,p+1,q+1]
    Q=poly((X+2*p-x)*(X+q-x)-1)
    P=poly(X**2+((prod(m)-x*x)//x)*X)
    if P.gcd(Q).degree()>0:continue
    forest_test(5,1,[-1,0,0],m,C,P,Q,'synthetic_fork')
    # Same prime fork, alternative source polynomial: may split at the child product.
    t=artificial(5,1,[-1,0,0],m,C)
    if t:forest_test(5,1,[-1,0,0],m,C,*t,'synthetic_generic')

# Root-residue packing via leading-coefficient interpolation and LTE.
for b in range(1,7):
    for z in range(18):
        if z%3==0:
            f=poly((X-1)**b)
        elif z%3==1:
            f=poly(prod(X-rng.choice([1,5,9,13,17,21]) for _ in range(b)))
        else:
            f=poly(X**b+sum(rng.randint(-25,25)*X**i for i in range(b)))
        m=rng.randint(1,11);s=(m+b-1)//b; M=2**m
        xs={x%(2**s) for x in range(M) if at(f,x)%M==0}
        assert len(xs)<=b
        gclasses={g%(2**max(0,s-2)) for g in range(2**max(0,m-2))
                  if at(f,pow(5,g,M))%M==0}
        assert len(gclasses)<=b
        counts['residue_packing_controls']+=1
        counts['nonempty_residue_controls']+=bool(xs)
        counts['nonempty_exponent_controls']+=bool(gclasses)
print(json.dumps(dict(sorted(counts.items())),sort_keys=True))
