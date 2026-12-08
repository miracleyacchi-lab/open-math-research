"""Exact finite telescope and subset/rank controls; no asymptotic theorem testing."""
from fractions import Fraction
from itertools import combinations
import json

def factor(n):
    ans={}
    d=2
    while d*d<=n:
        while n%d==0:
            ans[d]=ans.get(d,0)+1
            n//=d
        d+=1
    if n>1: ans[n]=ans.get(n,0)+1
    return ans

def product(xs):
    ans=1
    for x in xs: ans*=x
    return ans

counts={"exact_E_controls":0,"nonempty_source_forests":0,"prefixes":0,
        "row_subsets":0,"rank_controls":0,"child_products":0}
profiles=[]
for a,e in [(2,1),(6,1),(18,4)]:
    source_sets=[]
    for beta,N in [(2,a),(5,e)]:
        gamma=7-beta
        q=beta**N+1
        fq=factor(q)
        roots=[p for p in fq if p not in (2,5)]
        assert all(fq[p]==1 for p in roots)
        parents={p:None for p in roots}
        pending=list(roots)
        multipliers={}
        child_products={}
        while pending:
            p=pending.pop()
            fs=factor(p+1)
            children=[r for r in fs if r not in (2,5)]
            assert all(fs[r]==1 for r in children)
            m=2**fs.get(2,0)*5**fs.get(5,0)
            multipliers[p]=m
            child_products[p]=product(children)
            assert p+1==m*child_products[p]
            for r in children:
                assert r not in parents
                parents[r]=p
                pending.append(r)
        labels=sorted(parents)
        source_sets.append(set(labels))
        if not labels: continue
        counts["nonempty_source_forests"]+=1
        S=product(multipliers.values())
        F=product([Fraction(p+1,p) for p in labels])
        assert S==q*F/gamma**fq.get(gamma,0)
        assert F<2 and S<3*beta**N
        E=Fraction(1)
        for p in labels:
            low={r for r in labels if r<p}
            T=product(r for r in low if parents[r] not in low)
            lowS=product(multipliers[r] for r in low)
            lowF=product([Fraction(r+1,r) for r in low])
            assert lowS==T*lowF
            E=max(E,Fraction(min(beta**N,p+1),T))
            counts["prefixes"]+=1
        B=6*E*beta**N
        for k in range(1,len(labels)+1):
            for subset in combinations(labels,k):
                assert (min(subset)+1)*product(multipliers[p] for p in subset)<B
                counts["row_subsets"]+=1
        ms=sorted(multipliers.values(),reverse=True)
        pr=1
        for m in ms:
            pr*=m
            assert pr*m<B
            counts["rank_controls"]+=1
        for p in labels:
            assert child_products[p]*B>(p+1)**2
            counts["child_products"]+=1
        profiles.append({"a":a,"e":e,"beta":beta,"N":N,"ordinary_labels":labels,
                         "E_D":str(E),"S":S,"F":str(F)})
    assert not source_sets[0]&source_sets[1]
    P=source_sets[0]|source_sets[1]
    assert (2**a+1)*(5**e+1)*product(p+1 for p in P)==2**(a+1)*5**e*product(P)
    counts["exact_E_controls"]+=1
print(json.dumps({"status":"PASS","counts":counts,"profiles":profiles,
                  "limits":"No H2 witness. Finite checks of exact identities only; subexponential E_D uses prior all-cut paper theorem."},indent=2,sort_keys=True))
