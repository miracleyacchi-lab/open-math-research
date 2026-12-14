"""Exact certificate: no additional small true roots in either opposite-parity H2 branch.
Python 3.10+, standard library only. No enumeration of UPN or exponent bounds.
"""
from array import array
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt, prod

B = 10**6
spf = array('I', range(B+2))
for p in range(2, isqrt(B+1)+1):
    if spf[p] == p:
        for q in range(p*p, B+2, p):
            if spf[q] == q:
                spf[q] = p

def factors(n):
    out = []
    while n > 1:
        p = spf[n]
        out.append(p)
        n //= p
    return out

def order(base, p):
    d = p-1
    for q in set(factors(d)):
        while d % q == 0 and pow(base, d//q, p) == 1:
            d //= q
    assert pow(base,d,p) == 1
    return d

def divisors(d):
    ds = [1]
    for p in sorted(set(factors(d))):
        k = factors(d).count(p)
        ds = [x*p**j for x in ds for j in range(k+1)]
    return ds

P = [p for p in range(7, B+1, 6) if spf[p] == p]
D = {}  # complete ordinary descendant -> supplier maps, bottom-up
children = {}
for q in P:
    fs = [p for p in factors(q+1) if p not in (2,5)]
    if len(set(fs)) != len(fs) or any(p not in D for p in fs):
        continue
    sd = {}
    for p in fs:
        if p in sd or sd.keys() & D[p].keys():
            break
        sd[p] = q
        sd.update(D[p])
    else:
        D[q] = sd
        children[q] = fs
V = sorted(D)
parents = defaultdict(list)
for q in V:
    for p in children[q]:
        parents[p].append(q)
L = [q for q in V if not children[q]]
S = F(4,3)*F(25,24)*F(11,10)
for h in range(1, (B+1).bit_length()+1):
    z=2**h
    w=0
    while z <= B+1:
        if (h+w)%2: S -= F(2,z)
        w += 1
        z *= 5
assert S == F(12124939,921600000000)
T = F(B+2,B)
scale = F(4,3)*(1+F(1,2**20))*(1+F(1,5**41))/(1-S)

# Return zero on a direct contradiction, else the exact upper bound.
def bound(M, roots=(), forbid=()):
    roots = set(roots)
    forbid = set(forbid)
    own = {q:p for p,q in M.items()}
    if len(own) != len(M): return F(0)
    sup = M.copy()
    for q in set(M.values()) | roots:
        if q not in D: return F(0)
        for p,r in D[q].items():
            if sup.get(p,r) != r: return F(0)
            sup[p] = r
    if roots & sup.keys(): return F(0)
    good = {q for q in V if not (roots & D[q].keys()) and
            all(sup.get(p,r)==r for p,r in D[q].items())}
    U = {}
    for p in reversed(V):
        if p in roots: b=F(1)
        elif p in M: b=U[M[p]]
        else:
            b=max([T]+[U[q] for q in parents[p] if q in good and
                        own.get(q,p)==p and (p,q) not in forbid])
        U[p]=F(p+1,p)*b
    return scale*prod(U[p] for p in L)

def up9(x): return (x.numerator*10**9+x.denominator-1)//x.denominator

print('candidate census',len(P),len(V),len(L),'tail',S)
M={}
for p,q in [(7,13),(19,37),(31,61),(79,157),(199,397),(13,103),(37,73),(157,313)]:
    assert q in parents[p]
    c=bound(M,forbid=[(p,q)])
    assert 0<c<2
    print('forced edge',p,q,up9(c))
    M[p]=q
Me=M.copy()
for p,q in [(61,487),(499,997)]:
    c=bound(M,[313],[(p,q)])
    assert 0<c<2
    print('313 root forced edge',p,q,up9(c))
    M[p]=q
assert pow(5,2,13)==12 and pow(5,4,313)==312
assert pow(2,26,157)==156 and pow(2,6,13)==12
print('odd-a unrestricted remainder',up9(bound(M,[313])))
print('odd-e unrestricted remainder',up9(bound(Me)))

# Complete order census for every odd prime <= B other than 3,5.
groups={(2,2):defaultdict(list),(5,8):defaultdict(list),
        (2,4):defaultdict(list),(5,2):defaultdict(list)}
for q in range(7,B+1,2):
    if spf[q]!=q: continue
    m=q-1
    oddpart=m//(m&-m)
    for base,v in groups:
        z=pow(base,oddpart,q)
        if pow(z,v,q)!=1 or pow(z,v//2,q)==1: continue
        d=order(base,q)//v
        assert d%2 and pow(base,v*d//2,q)==q-1
        groups[base,v][d].append(q)

large_forbidden=(11497,18013,11071)
def check_case(case):
    odd_a=case=='odd_a'
    types=[(2,2),(5,8)] if odd_a else [(2,4),(5,2)]
    out={}
    for base,v in types:
        gg=groups[base,v]
        remain=[]
        for d,qs in sorted(gg.items()):
            if odd_a and base==2:
                if any(p%6!=1 or p==7 for p in factors(d)): continue
            elif odd_a and base==5:
                if any(d%p==0 for p in (3,5,7)+large_forbidden): continue
            elif base==2:
                if any(d%p==0 for p in (3,5,13)): continue
            else:
                if any(p%6!=1 or p in (7,13,19,31,37) for p in factors(d)): continue
                if any(d%p==0 for p in large_forbidden): continue
            forced={q for k in divisors(d) for q in gg.get(k,[])}
            if odd_a and base==2 and 313 in forced: continue
            roots=forced|({313} if odd_a else set())
            c=bound(M if odd_a else Me,roots)
            if c>=2:
                remain.extend((q,d,up9(c)) for q in qs if not (odd_a and q==313))
        out[base]=sorted(remain)
        print(case,'remaining',base,out[base])
    return out
assert check_case('odd_a')=={2:[(29179,1621,2002078798),(39979,2221,2002550927),(145897,6079,2002051353)],5:[(934393,38933,2000655794)]}
assert check_case('odd_e')=={2:[(997,83,2002614874),(971077,80923,2002252577)],5:[]}

# Explicit larger root obstructions: primality by trial division.
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
for base,exponent,q,r in [(2,1621,2995609,647),(2,2221,1745707,436427),
                         (2,6079,9325187,9325187),(5,4*38933,10534646873,10534646873),
                         (2,166,46202197673,46202197673)]:
    assert prime(q) and prime(r)
    assert pow(base,exponent,q)==q-1
    assert r==q or (q+1)%r==0
    assert r%3==2 and r!=5
    print('larger witness',base,exponent,q,r)
q=12469586917
assert prime(q) and prime(3301)
assert pow(2,2*80923,q)==q-1
assert (q+1)%3301==0 and (3301+1)%13==0 and Me[13]==103
print('larger witness',2,2*80923,q,3301,13)
print('PASS: opposite-parity root exclusions at B=1000000')
