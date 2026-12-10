#!/usr/bin/env python3
"""Independent exact certificate replay and finite arithmetic regressions."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod, gcd
from pathlib import Path
import json, random

@lru_cache(None)
def prime(p):
    return p >= 2 and (p == 2 or p % 2 and all(p % d for d in range(3,isqrt(p)+1,2)))

def factor(n):
    f=Counter();p=2
    while p*p<=n:
        while n%p==0:n//=p;f[p]+=1
        p=3 if p==2 else p+2
    if n>1:f[n]+=1
    return f

def val(n,p):
    v=0
    while n%p==0:n//=p;v+=1
    return v

C=Counter()

def check_witness(w,certified=frozenset()):
    d,q=w['d'],w['q'];assert d>=1
    edges=[tuple(map(int,z)) for z in w['edges']]
    reached=set();counts=Counter();seen=set()
    for p,r,k in edges:
        assert (p,r) not in seen and k>=1 and r not in (2,5)
        assert r in certified or prime(r)
        seen.add((p,r))
        if p==0:assert pow(5,d,r**k)==r**k-1
        else:assert p in reached and (p+1)%r**k==0
        reached.add(r);counts[r]+=k;C['certificate_edges']+=1
    if w.get('kind')=='support':assert len(edges)==1 and edges[0][:2]==(0,q) and q%3==2
    else:assert counts[q]>=2
    C['certificates']+=1;C['support' if w.get('kind')=='support' else 'collision']+=1

def certificate_checks():
    ws=json.loads(Path('witnesses.json').read_text())
    assert len(ws)==628
    for w in ws:check_witness(w)
    x=json.loads(Path('extra_witnesses.json').read_text());p=int(x['root'])
    f=prod(q**k for q,k,a in x['factors']);assert (p-1)%f==0 and f*f>p
    for q,k,a in x['factors']:
        assert prime(q) and pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
        C['pocklington_checks']+=1
    # Pocklington: each prime divisor r of p has f | r-1, so r>sqrt(p).
    check_witness({'d':103,'q':3,'kind':'collision','edges':x['conflict']},frozenset([p]))
    check_witness({'d':151,'q':x['d151_root'],'kind':'support','edges':[[0,x['d151_root'],1]]})
    seeds=[w['d'] for w in ws]+[103,151]
    D=(5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)
    prior=(43,44,46,52,58,61,67,68,73,74,79) # inherited separately certified classes
    literal=[e for e in range(41,5001) if (e%2==0 or e%6==1) and e%8 and all(e%(2*d)!=d for d in D) and all(e%p for p in (11497,18013,11071))]
    sib=[e for e in range(41,5001) if e%8==0 and all(e%(2*d)!=d for d in D) and val(e,2) not in (19,23,24,32)]
    covered=lambda e,ds:any(e%(2*d)==d for d in ds)
    C['literal_count']=len(literal);C['literal_excluded']=sum(covered(e,seeds) for e in literal)
    C['literal_with_prior']=sum(covered(e,seeds+list(prior)) for e in literal)
    C['sibling_count']=len(sib);C['sibling_excluded']=sum(covered(e,seeds) for e in sib)
    assert (C['literal_count'],C['literal_excluded'],C['literal_with_prior'])==(1163,611,629)
    assert (C['sibling_count'],C['sibling_excluded'])==(78,62)

def root_floor(n,d):
    lo,hi=0,1<<(1+(n.bit_length()+d-1)//d)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**d<=n:lo=m
        else:hi=m
    return lo

def rational_power_floor(x,a):return root_floor(x**a.numerator,a.denominator)

def band_checks():
    # Actual small primes and synthetic odd smooth rows, not UPN solutions.
    for t in range(3,13):
        X=2**t
        for real in (True,False):
            rows=[(s,tuple(q for q,k in factor(s+1).items() if q!=2 and k==1)) for s in range(X+1,2*X,2) if not real or prime(s)]
            for j in (1,2,3):
                cap=Counter(I for s,u in rows for I in combinations(u,j))
                for I,n in cap.items():
                    assert (n-1)*prod(I)<=X
                    C['band_progression']+=1
                for alpha in (F(1,3),F(1,2),F(2,3),F(3,4)):
                    r=int(1/(1-alpha))+1
                    beta=(alpha/(r-1)+1-alpha)/2
                    assert alpha/(r-1)<beta<1-alpha
                    L=rational_power_floor(X,alpha);B=rational_power_floor(X,beta)
                    low={I for I,n in cap.items() if n<=L};small={I for I in low if prod(I)<=B}
                    mass_small=F(0);mass_large=F(0);used=Counter()
                    for s,u in rows:
                        Is=list(combinations(u,j));taken=set();match=[]
                        for I in Is:
                            if I in low and not taken.intersection(I):
                                match.append(I);taken.update(I)
                                if len(match)==r:break
                        if any(I in small for I in Is):mass_small+=F(1,s-1)
                        elif len(match)==r:
                            qs=[prod(I) for I in match];amp=sum((F(1,r*q**r) for q in qs),F(0))
                            assert s-1>=prod(qs) and F(1,s-1)<=F(1,prod(qs))<=amp
                            mass_large+=F(1,s-1);used.update(match);C['matching_rows']+=1
                        if len(match)<r:
                            rest=[q for q in u if q not in taken]
                            assert all(I not in low for I in combinations(rest,j))
                            C['clique_complements']+=1
                    assert len(small)<=B and mass_small<=F(B*L,X-1)
                    assert all(n<=cap[I] for I,n in used.items())
                    rhs=sum((F(n,r*prod(I)**r) for I,n in used.items()),F(0))
                    assert mass_large<=rhs<=F(L,r*(r-1)*B**(r-1))
                    C['band_profiles']+=1

def small_product_checks():
    # Explicit positive instances of disjoint tuple matchings in relaxed rows.
    rng=random.Random(1052);ps=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
    for _ in range(2000):
        j=rng.randint(1,4);r=rng.randint(2,min(5,len(ps)//j));u=rng.sample(ps,j*r)
        qs=[prod(u[i*j:(i+1)*j]) for i in range(r)]
        s=2**rng.randint(1,10)*prod(qs)-1;X=1<<(s.bit_length()-1)
        assert min(qs)**r<=prod(qs)<=(s+1)//2<=X
        # This proves that every matching includes a tuple product <= X^(1/r).
        assert min(qs)<=root_floor(X,r)
        C['small_product_matchings']+=1
    for K in range(18,10001):
        r=isqrt(K//2);B=K//2
        assert r*r+B<=K and r>=3
        C['growing_tuple_budget']+=1

def lte_checks():
    ps=[p for p in range(2,100) if prime(p)]
    for p in ps:
        for e in range(1,65):
            n=p**e+1
            for r in ps:
                if r in (2,p):continue
                v=val(n,r)
                if v:
                    d=next(i for i in range(1,r) if pow(p,i,r)==1)
                    assert d%2==0 and e%(d//2)==0 and (e//(d//2))%2==1
                    assert v==val(p**(d//2)+1,r)+val(e,r)
                    C['lte_hits']+=1
                assert r**v<=2*p**((r-1)//2)*r**val(e,r)
                C['lte_valuations']+=1
            for R in (7,17,41,97):
                J=[r for r in ps if r!=2 and r!=p and r<=R]
                lo=prod(r**val(n,r) for r in J)
                assert lo<=2**len(J)*p**sum((r-1)//2 for r in J)*e
                C['source_small_base_products']+=1
    for es in ({2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},{2:6,3:1,5:1,7:1,13:1},{2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}):
        xs={p:p**e for p,e in es.items()};assert prod(x+1 for x in xs.values())==2*prod(xs.values())
        for R in range(3,314,2):
            J=[p for p in es if 3<=p<=R];N=prod(xs[p] for p in J)
            A=prod(q**val(xs[p]+1,q) for p in J for q in J)
            D=prod(q**val(xs[p]+1,q) for p in es if p not in J for q in J)
            O=prod(q**val(xs[p]+1,q) for p in J for q in es if q>R)
            T=2**sum(val(xs[p]+1,2) for p in J)
            assert N==A*D and prod(xs[p]+1 for p in J)==A*O*T
            assert A<=2**(len(J)**2)*prod(p**sum((q-1)//2 for q in J) *es[p] for p in J)
            C['actual_cut_products']+=1

def main():
    certificate_checks();band_checks();small_product_checks();lte_checks()
    print(json.dumps(C,sort_keys=True));print('PASS: exact certificate and finite arithmetic checks; no H2 witness or Lean verification.')
if __name__=='__main__':main()
