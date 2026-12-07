"""Finite exact controls for the prescribed-core escaping-parent theorem.

SymPy proposes factors/primes; recursively checked full Lucas certificates
verify all primes used in the retained records. This is not an H2 solver.
"""
import json, math
from collections import Counter
from functools import lru_cache
import sympy as sp
from sympy.ntheory.modular import crt

CERTS = {2: {"factors": [], "base": 1}}

@lru_cache(None)
def fac(n):
    out = tuple((int(p), int(e)) for p,e in sp.factorint(n).items())
    assert math.prod(p**e for p,e in out) == n
    for p,e in out:
        certify(p)
    return out

def certify(n):
    if n in CERTS:
        return
    assert n > 2 and sp.isprime(n)
    fs = fac(n-1)
    for a in range(2, 10000):
        if pow(a,n-1,n)==1 and all(pow(a,(n-1)//q,n)!=1 for q,e in fs):
            CERTS[n] = {"factors": list(fs), "base": a}
            return
    raise AssertionError(("no Lucas base found",n))

def roots_of(C):
    incoming=Counter()
    for p in C:
        certify(p)
        for q,e in fac(p+1):
            if q not in (2,5):
                assert q in C and e==1
                incoming[q]+=e
    assert all(e==1 for e in incoming.values())
    assert all(p%3==1 for p in C)
    return sorted(set(C)-set(incoming))

def closure(p):
    pending=[p]; rows={}; incoming=Counter({p:1})
    while pending:
        z=pending.pop()
        if z in rows: continue
        f=dict(fac(z+1)); rows[z]=f
        for q,e in f.items():
            if q not in (2,5): incoming[q]+=e; pending.append(q)
    return {
        "ordinary_admissible": all(v==1 for v in incoming.values()),
        "three_free":3 not in rows,
        "size":len(rows),
        "W":sum(f.get(5,0) for f in rows.values()),
        "H":sum(f.get(2,0) for f in rows.values()),
        "rows":{str(k):dict(v) for k,v in sorted(rows.items())},
        "collisions":{str(k):v for k,v in sorted(incoming.items()) if v>1}
    }

def a_filters(a):
    return (a%6 not in (3,5) and a%10!=5 and a%14!=7
        and all(a%(2**(r+1)) != 2**r for r in
          [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32]))

configs=[([7],7,1),([7],11,1),([7,13],13,1),([19],19,1),([7],7,3)]
records=[]; examined=0
for C,B,w in configs:
    roots=roots_of(C); R=math.prod(roots)
    t=int(sp.nextprime(B))
    while t%3!=2:t=int(sp.nextprime(t))
    certify(t)
    mods=[8,9,5**(w+1)]; residues=[3,4,5**w-1]
    for q in list(sp.primerange(7,B+1))+[t]:
        q=int(q)
        mods.append(q*q if q in roots else q)
        residues.append(q-1 if q in roots else 2)
    residue,M=map(int,crt(mods,residues)); found=[]
    for j in range(100000):
        p=residue+M*j; examined+=1
        if p<=B or not sp.isprime(p):continue
        if pow(2,(p-1)//3,p)!=1:continue
        fm=dict(fac((p-1)//2)); J=(p+1)//(4*5**w*R)
        fj=dict(fac(J))
        if any(v!=1 for v in fm.values()) or any(v!=1 for v in fj.values()):continue
        certify(p)
        order=p-1
        for q in dict(fac(p-1)):
            while order%q==0 and pow(2,order//q,p)==1:order//=q
        assert order%4==2
        assert pow(2,order,p)==1
        assert all(pow(2,order//q,p)!=1 for q,e in fac(order))
        d=order//2; fd=dict(fac(d)); a=d if d%3==1 else t*d
        assert all(q>B and e==1 for q,e in fd.items())
        assert d%t and a%6==1 and a_filters(a)
        assert all(e==1 for q,e in fac(a))
        assert p+1==4*5**w*R*J
        assert all(q>B for q in fj) and math.gcd(J,R)==1
        assert pow(2,a,p)==p-1
        direct=dict(fac(p+1))
        assert direct[2]==2 and direct[5]==w
        assert all(direct[q]==1 for q in roots)
        assert set(q for q in direct if q not in (2,5) and q<=B)==set(roots)
        found.append({"p":p,"d":d,"a":a,"J":J,
                      "p_minus_one_over_two_factors":fm,"J_factors":fj,
                      "source_valuation_one":pow(2,a,p*p)!=(p*p-1),
                      "full_single_root_closure":closure(p)})
        if len(found)==5:break
    assert len(found)==5
    records.append({"C":C,"B":B,"w":w,"R":R,"t":t,
                    "residue":residue,"modulus":M,"controls":found})

# Independent verification of every recursive Lucas object. No primality oracle.
checked=set()
def verify_cert(n):
    if n in checked:return
    assert n in CERTS
    if n==2:checked.add(n);return
    c=CERTS[n];fs=c["factors"];a=c["base"]
    assert math.prod(q**e for q,e in fs)==n-1
    assert len(set(q for q,e in fs))==len(fs)
    for q,e in fs: assert 1<q<n and e>=1;verify_cert(q)
    assert pow(a,n-1,n)==1 and all(pow(a,(n-1)//q,n)!=1 for q,e in fs)
    checked.add(n)
for n in sorted(CERTS):verify_cert(n)
flat=[x for r in records for x in r["controls"]]
print(json.dumps({"status":"PASS","scope":"PRESCRIBED_CORE_LOCAL_CONTROLS_NOT_H2",
    "examined_progression_terms":examined,"controls":len(flat),
    "full_closure_admissible":sum(x["full_single_root_closure"]["ordinary_admissible"] for x in flat),
    "full_closure_admissible_and_three_free":sum(x["full_single_root_closure"]["ordinary_admissible"] and x["full_single_root_closure"]["three_free"] for x in flat),
    "source_valuation_one_controls":sum(x["source_valuation_one"] for x in flat),
    "certified_prime_count":len(checked),"records":records,
    "lucas_certificates":{str(n):CERTS[n] for n in sorted(CERTS)}},indent=2))
