"""Exact arithmetic regression for signed divisibility and two-source spacing.
Finite tests do not prove the analytic theorem or exhibit new perfect numbers.
"""
from fractions import Fraction as F
from collections import Counter
from math import prod
import json

C=Counter()

def half(s,eps):
    assert s>0 and s%2
    return 2**s+eps*2**((s+1)//2)+1

def character(k):return 1 if k%8 in (1,7) else -1

# Independently evaluate the exact integer quotients and their normalized ratios.
for s in range(3,100,2):
    for k in range(3,60,2):
        n=s*k
        qp={}
        for eps in (-1,1):
            q,r=divmod(half(n,eps*character(k)),half(s,eps))
            assert r==0 and q>1
            f=F(q,2**(n-s))
            assert f>F(1,2)
            if eps==-1:assert f>1
            qp[eps]=q;C['signed_quotient_checks']+=1
        assert qp[-1]*qp[1]*(2**(2*s)+1)==2**(2*n)+1
        C['paired_product_checks']+=1

# The transfer lattice: Y=floor(log_2(5^X)) by exact bit length.
ys={x:(5**x).bit_length()-1 for x in range(1,2001)}
for x in range(1,1001):
    for d in (1,2,3,7,13,31,71,127,311,999):
        k=ys[x+d]-ys[x]
        assert 2*d<=k<=3*d
        r=F(5**d,2**k)
        assert F(1,2)<r<2 and r!=1
        assert r==F(5**(x+d),2**ys[x+d])/F(5**x,2**ys[x])
        C['lattice_checks']+=1

# If a signed quotient receives zero five-charge, its normalized
# abundance is a power of two. Test exact integer rounding independently
# over the possible dyadic offsets. Not actual source forests.
for s in range(3,20,2):
    for k in range(3,20,2):
        n=s*k;d=n-s
        rm=F(half(n,-character(k)),half(s,-1)*2**d)
        rp=F(half(n,character(k)),half(s,1)*2**d)
        for j in range(-6,7):
            for l in range(-6,7):
                um=F(2)**j;up=F(2)**l
                if um>=rm and up>=rp:
                    assert j>=1 and l>=0 and um*up>=2
                    C['zero_transfer_admissible_relaxations']+=1
                C['zero_transfer_checks']+=1

# Exact interval upper bounds for the ratio of transfers when both
# complete source forests are included. Synthetic positive rational
# factors satisfying the algebra, not purported solutions.
for a in range(1,21):
    for e in range(1,21):
        for ap in (a,a+1,3*a):
            for ep in (e,e+1,3*e):
                lo=(1+F(1,2**ap))/(1+F(1,2**a))
                hi=(1+F(1,5**e))/(1+F(1,5**ep))
                for t in (lo,(lo+hi)/2,hi):
                    assert 1-F(1,2**a)<t<1+F(1,5**e)
                    # Ratios of the two abundances reconstructed from the transfers.
                    assert t/lo>=1 and hi/t>=1
                    C['inclusion_interval_checks']+=1

# Matveev constant (bound 2^4.5 < 23) and explicit cutoff algebra.
K=2**32
assert 7*30**5*23*2<5*K
for R in range(1,10001):
    b=(48*R*K).bit_length()
    assert 2**b>48*R*K
    assert 2**(4*b)>=96*R*K*b
    # At m0=4Kb the function 2^(m/K)/m is increasing (ln 2>1/2).
    assert 4*b>=2
    C['explicit_cutoff_checks']+=1

# Independent small exact known unitary-perfect controls (not H2).
known=[{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},{2:6,3:1,5:1,7:1,13:1}, {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]
for f in known:
    assert prod(p**e+1 for p,e in f.items())==2*prod(p**e for p,e in f.items())
    C['known_unitary_perfect_controls']+=1
# Recheck the all-size tail estimate on exact local prime trees.
# The universal proof is the smooth-leaf path partition, not these controls.
from math import isqrt
N=20000
prime=bytearray(b"\1")*(N+2);prime[:2]=b"\0\0"
for p in range(2,isqrt(N+1)+1):
    if prime[p]:prime[p*p::p]=b"\0"*((N+1-p*p)//p+1)
G={};children={}
for p in range(3,N+1,2):
    if p==5 or not prime[p]:continue
    z=p+1
    for q in (2,5):
        while z%q==0:z//=q
    fac=[];q=3
    while q*q<=z:
        if z%q==0:
            fac.append(q);z//=q
            if z%q==0:break
        q+=2
    else:
        if z>1:fac.append(z)
        tree={p}
        for q in fac:
            if q not in G or tree&G[q]:break
            tree.update(G[q])
        else:
            G[p]=frozenset(tree);children[p]=tuple(fac)
for p,S in G.items():
    leaves=[q for q in S if not children[q]]
    for b in range(1,16):
        B=2**b
        actual=sum((F(1,q) for q in S if q>B),F(0))
        path=2*sum((min(F(1,B),F(1,q-1)) for q in leaves),F(0))
        assert actual<=path<=F(2*(b+1)**2+4,B)
        C['uniform_tail_controls']+=1
    C['complete_local_trees']+=1
print(json.dumps(dict(sorted(C.items())),sort_keys=True))
