from fractions import Fraction as F
from functools import lru_cache
from math import gcd, lcm, prod, isqrt, factorial
import json

@lru_cache(None)
def factor(n):
    out=[]; p=2
    while p*p<=n:
        if n%p==0:
            k=0
            while n%p==0:n//=p;k+=1
            out.append((p,k))
        p=3 if p==2 else p+2
    if n>1:out.append((n,1))
    return tuple(out)

def v(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k

def ordp(b,p):
    assert factor(p)==((p,1),) and b%p
    d=p-1
    for q,_ in factor(d):
        while d%q==0 and pow(b,d//q,p)==1:d//=q
    assert pow(b,d,p)==1
    return d

def ord_factors(n):return tuple((p,k) for p,k in factor(n) if p not in (2,5))

@lru_cache(None)
def closure(n):
    s=dict(ord_factors(n));todo=list(s);seen=set()
    while todo:
        p=todo.pop()
        if p in seen:continue
        seen.add(p)
        for q,k in ord_factors(p+1):
            s[q]=s.get(q,0)+k;todo.append(q)
    return frozenset(seen) if all(k==1 for k in s.values()) else None

def W(S):return sum(v(p+1,5) for p in S)
def H(S):return sum(v(p+1,2) for p in S)
def abundance(S):return prod((F(p+1,p) for p in S),start=F(1))
def charged_roots(n):
    assert closure(n) is not None
    return frozenset(p for p,_ in ord_factors(n) if W(closure(p))>0)

def hull(R,c):
    d=lcm(*(ordp(2,r)//2 for r in R))
    if c:d=lcm(d,2*5**(c-1))
    return d

def candidates(d,c):
    if d==1:return {1}
    if d==2:return {2,6} if c==1 else {2}
    b=2**v(d,2); f=factor(d//b)
    if b>=4 and len(f)==1 and f[0][0]>=5:return {d,d*f[0][0]}
    return {d}

# Recompute the inherited anchor13 certificate by an independent sieve/descending DP.
B=16384
prime=bytearray(b'\x01')*(B+1);prime[0:2]=b'\x00\x00'
for p in range(2,isqrt(B)+1):
    if prime[p]:prime[p*p:B+1:p]=b'\x00'*((B-p*p)//p+1)
allowed=[p for p in range(3,B) if prime[p] and p%3==1 and p not in (7,13)]
S=set(allowed); caps={}; transitions=0

def envelope(p):return F(p+1,p-1)
# Reverse enumeration of exact unary parents via factorization of q+1.
parents={p:[] for p in allowed}
for q in allowed:
    rem=q+1
    while rem%2==0:rem//=2
    while rem%5==0:rem//=5
    if rem in S and rem<q:parents[rem].append(q)
for p in reversed(allowed):
    cutoff=min(B,2*p*(p+2)-1)
    vals=[envelope(cutoff)]
    for q in parents[p]:
        if q<cutoff:vals.append(caps[q]);transitions+=1
    caps[p]=F(p+1,p)*max(vals)
leaves=[]
for p in allowed:
    rem=p+1
    while rem%2==0:rem//=2
    while rem%5==0:rem//=5
    if rem==1:leaves.append(p)
# Sum the infinite smooth-pair tail with 2 first, independent of reverse parent DP.
G=F(0); h=1
while 2**h<=B+1:
    t=0
    while 2**h*5**t<=B+1:t+=1
    G+=F(5,4*2**h*5**t);h+=1
G+=F(5,4)*F(1,2**(h-1))
C=F(64,39)*prod(caps[p] for p in leaves)/(1-2*G)
T=lambda a:F(2)/((1+F(1,2**a))*(1+F(1,5**41)))
assert G==F(28637,51200000)
assert C<F(1987,1000) and C<T(8) and F(3,4)*C<T(2)
assert C*envelope(665)<T(8) and C*F(333,332)<T(8)

# Source-exclusive markers; actual exact orders and local closures.
orders={str(p):[ordp(2,p),ordp(5,p)] for p in (41,313)}
assert orders=={'41':[20,20],'313':[156,8]}
assert (2**26+1)==5*53*157*1613 and factor(53)==((53,1),)
assert v(54,3)==3
assert closure(313)==frozenset((313,157,79)) and W(closure(313))==1
assert closure(41)==frozenset((41,3,7)) and W(closure(41))==0
# The H2 residue interface only; these profiles are not claimed to be solutions.
profiles=0; keys={}
for e in range(41,1001):
    if e%8==0 or (e%2 and e%6!=1):continue
    for c in range(3):
        if c!=1 and e%8!=4:continue
        w=e-c; m=(e%8==4)
        key=(w,m)
        if key in keys:assert keys[key]==(e,c)
        keys[key]=(e,c);profiles+=1
        recovered=(4-w%8) if m else 1
        assert recovered==c

# Independent explicit finite source check (trial division, no probable-prime tests).
Bsrc={}
for a in range(1,33):
    Q=2**a+1; S0=closure(Q)
    if S0 is None:continue
    R=charged_roots(Q);c=v(Q,5);d=hull(R,c)
    assert c<=2 and a%d==0 and (a//d)%2 and a in candidates(d,c)
    Bsrc[a]=(R,c)
pairs=0; actual_nonidentical_pairs=0; actual_ambiguous_candidates=0
for a,(R,c) in Bsrc.items():
    for aa,(RR,cc) in Bsrc.items():
        if v(a,2)!=v(aa,2):
            assert not R&RR;continue
        g=gcd(a,aa);Q=2**g+1
        assert gcd(2**a+1,2**aa+1)==Q and closure(Q) is not None
        assert charged_roots(Q)==R&RR and v(Q,5)==min(c,cc)
        d=hull(R&RR,min(c,cc));assert g in candidates(d,min(c,cc))
        DD=prod(R&RR); assert g<=25*DD**2
        pairs+=1;actual_nonidentical_pairs+=a!=aa
        actual_ambiguous_candidates+=len(candidates(d,min(c,cc)))>1
# Three genuine exact balances (outside H2); correct source markers and roots.
controls=[]
for a,e in [(2,1),(6,1),(18,4)]:
    B0,C0=closure(2**a+1),closure(5**e+1)
    assert B0 is not None and C0 is not None and not B0&C0
    P=B0|C0
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    D=prod(charged_roots(2**a+1)|charged_roots(5**e+1)); c=v(2**a+1,5)
    assert (D%313==0)==(e%8==4)
    assert (4-W(P)%8 if D%313==0 else 1)==c
    controls.append({'a':a,'e':e,'c':c,'D':D,'W':W(P),'H2':False})

# Purely combinatorial two-candidate gcd-class selection controls. They are not source examples.
combinatorial=0
from itertools import product
for r in range(2,9):
    for bits in product((0,1),repeat=2*r-1):
        assert max(bits.count(0),bits.count(1))>=r
        combinatorial+=1
result={'status':'PASS','anchor13':{'B':B,'allowed_primes':len(allowed),'low_leaves':leaves,'unary_transitions':transitions,'high_tail':str(G),'cap':str(C),'cap_approx':float(C),'threshold_checks':5},'marker_orders':orders,'residue_profiles':profiles,'admissible_binary_exponents':list(Bsrc),'equal_dyadic_ordered_pairs':pairs,'nonidentical_ordered_pairs':actual_nonidentical_pairs,'two_candidate_cases':actual_ambiguous_candidates,'exact_E_controls':controls,'combinatorial_controls':combinatorial,'scope':'Exact finite checks of constants and identities; no H2 solution; no finite test substituted for a general theorem.'}
print(json.dumps(result,indent=2,sort_keys=True))
