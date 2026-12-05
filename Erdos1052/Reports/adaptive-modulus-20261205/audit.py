from collections import Counter
from itertools import product
from math import prod,isqrt
from random import Random
import json

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
P=[p for p in range(3,230) if prime(p)]
rng=Random(1052)

def hist_axis(q,L,l):
    # The prefix cell and the first singleton have offset zero.
    return Counter(pow(q,i,l) for i in [0]+list(range(L))) if L else Counter({1:1})

def conv(a,b,l):
    c=Counter()
    for x,n in a.items():
        for y,m in b.items(): c[x*y%l]+=n*m
    return c

def cut(avail,M):
    k={q:0 for q in avail}; v=1
    if prod(q**j for q,j in avail.items())<M:return None
    for q,j in sorted(avail.items()):
        if j and q>=M:
            k[q]=1; return k,q
    for q,j in sorted(avail.items()):
        for _ in range(j):
            k[q]+=1; v*=q
            if v>=M:return k,v
    raise AssertionError('crossing should exist')

c=Counter()
assert cut({3:0,5:0},100) is None
assert cut({3:1,101:1},100)[1]==101
assert cut({3:2,5:2},10)[1]==45
c['crossing_edge_controls']=3
for l in P:
    if l<5:continue
    H={1}
    for q in [q for q in P if q<l]:
        powers={pow(q,i,l) for i in range(l-1)}
        H={x*y%l for x in H for y in powers}
    assert H==set(range(1,l))
    assert pow(l-2,2,l)==(-(l-4))%l
    c['generator_primes']+=1

for l in P[:10]:
    if l<7:continue
    small=[q for q in P if q<l]; T=l+3
    for _ in range(50):
        js={q:rng.randint(T,T+30) for q in small}
        js[l]=rng.randrange(T)
        for q in rng.sample([q for q in P if q>l],3):js[q]=rng.randrange(20)
        M=rng.choice([64,256,1024,10000]); b=2**rng.randrange(2,20)
        av={q:j-(T if q<l else 0) for q,j in js.items() if q!=l}
        z=cut(av,M)
        if z is None:
            assert prod(q**j for q,j in js.items())<M*l**(T-1)*prod(q**T for q in small)
            c['small_complement']+=1;continue
        ks,d0=z;ks[l]=0
        assert d0>=M and d0%l and all(0<=ks[q]<=js[q] for q in js)
        assert all(js[q]-ks[q]>=T for q in small)
        if not any(q>=M and j for q,j in av.items()):assert d0<M*M
        L={q:js[q]-ks[q] for q in js}; G=prod(v+1 for v in L.values());H=Counter({b*d0%l:1})
        for q,v in L.items():
            if q!=l:H=conv(H,hist_axis(q,v,l),l)
        assert sum(H.values())*(js[l]+1)==G
        n=H[l-1];C=T*(4*(l-1))**len(small)
        assert n*C>=G
        assert n>0
        c['reserved_cut_profiles']+=1
        c['forced_residue_checks']+=1
        # Every target in the small-prime convolution has the promised mass.
        Hs=Counter({1:1})
        for q in small:Hs=conv(Hs,hist_axis(q,L[q],l),l)
        den=prod(L[q]+1 for q in small);F=(4*(l-1))**len(small)
        assert sum(Hs.values())==den
        for t in range(1,l):
            assert Hs[t]*F>=den;c['all_target_bounds']+=1
        # independently enumerate each offset residue count
        for q in small:
            for t in range(l-1):
                cnt=sum(i%(l-1)==t for i in [0]+list(range(L[q])))
                assert cnt*4*(l-1)>=L[q]+1;c['axis_residue_bounds']+=1

for r in range(2,21):
    for _ in range(200):
        L=[rng.randint(1,1000) for __ in range(r)];G=prod(x+1 for x in L)
        N=(G+prod(1-x for x in L))//2
        assert (G+prod(1-x for x in L))%2==0
        if r%2==0:assert 2*N>=G
        else:assert G**(r-1)<=N**r
        assert G<=N*(min(L)+1)
        c['parity_profiles']+=1

# Check every actual offset in compact, explicit Cartesian products.
for l in (5,7,11):
    small=[q for q in P if q<l]
    L=[l-1]*len(small);G=prod(x+1 for x in L)
    a=Counter()
    for offsets in product(*([0]+list(range(x)) for x in L)):
        a[prod(pow(q,i,l) for q,i in zip(small,offsets))%l]+=1
    h=Counter({1:1})
    for q,x in zip(small,L):h=conv(h,hist_axis(q,x,l),l)
    assert a==h and sum(a.values())==G
    c['cartesian_profiles']+=1;c['cartesian_cells']+=G

# Actual exact balances (not H2; only smoke controls for the domain).
for a,e,P0 in [(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])]:
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P0)==2**(a+1)*5**e*prod(P0)
    c['known_E_controls']+=1
print(json.dumps(dict(sorted(c.items())),indent=2))
