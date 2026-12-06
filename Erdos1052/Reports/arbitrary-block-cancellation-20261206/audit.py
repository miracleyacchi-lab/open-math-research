"""Exact finite checks for arbitrary-depth, disjoint admissible cut blocks.

The previous Boolean audit supplies only factorization, complete prime-tree
fixtures, valuations, abundance and ideal generation. Block families, signed
pair differences, fiber products and bounds are implemented here. Enumeration
limits are testing choices, never hypotheses of the theorem.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, prod
from pathlib import Path
import hashlib
import importlib.util
import json
import platform
import sympy

previous = Path(__file__).resolve().parents[1] / 'boolean-cut-cancellation-20261206' / 'audit.py'
spec = importlib.util.spec_from_file_location('old_fixture_builders', previous)
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
C, EXAMPLES = Counter(), {}
THETAS = (Fraction(1, 4), Fraction(1, 2), Fraction(3, 5), Fraction(4, 5), Fraction(5, 6))


def partitions(items):
    """Canonical set partitions of disjoint nonempty vertex sets."""
    if not items:
        yield ()
        return
    first, *tail = items
    for parts in partitions(tail):
        yield (first,) + parts
        for i in range(len(parts)):
            yield parts[:i] + (parts[i] | first,) + parts[i+1:]


def make_data(beta, host, d, k):
    gamma = 7-beta
    vertices = frozenset(host[1])
    H = sum(old.valuation(p+1, beta) for p in vertices)
    W = sum(old.valuation(p+1, gamma) for p in vertices)
    t = gamma**k-beta**d
    assert 0 < t < beta**d and k >= W
    assert old.abundance(vertices) < Fraction(gamma**k, beta**d) < 2

    @lru_cache(None)
    def row(A):
        assert A <= vertices
        assert all(host[1][p] is None or host[1][p] in A for p in A)
        rest = vertices-A
        frontier = tuple(sorted(p for p in rest if host[1][p] not in rest))
        h = sum(old.valuation(p+1, beta) for p in rest)
        w = sum(old.valuation(p+1, gamma) for p in rest)
        V, R = beta**h*gamma**w, prod(frontier)
        Delta, u = V-R, gamma**(k-w)*R-beta**(d+h)
        assert Delta >= 0 and u > 0 and gcd(u, beta) == 1
        assert u+gamma**(k-w)*Delta == beta**h*t
        g = gcd(u, Delta)
        assert g == gcd(t, Delta) and t % g == 0
        C['cut_identity_checks'] += 1
        return {'g':g, 'u':u, 'Delta':Delta, 'V':V, 'R':R,
                'h':h, 'w':w, 'frontier':frontier}

    return row, t, H, W


def check_cube(beta, host, d, k, row, A0, blocks, scope, Q=None):
    r = len(blocks)
    assert r >= 1 and all(blocks)
    assert sum(map(len, blocks)) == len(frozenset().union(*blocks))
    assert all(not (A0 & B) for B in blocks)
    gamma, t = 7-beta, (7-beta)**k-beta**d
    base = row(A0)
    pairs = sorted((old.abundance(B), B) for B in blocks)
    pairs.sort(key=lambda x:x[0].denominator)
    ratios = tuple(x[0] for x in pairs)
    blocks = tuple(x[1] for x in pairs)
    weights = tuple(x.denominator for x in ratios)
    gaps = tuple(x.numerator-x.denominator for x in ratios)
    assert all(x > 1 for x in ratios) and all(x > 0 for x in gaps)
    for B, ratio, weight in zip(blocks, ratios, weights):
        assert weight == prod(p for p in base['frontier'] if p in B)
        assert weight > 1
        row(A0 | B)
        C['exact_consumed_root_denominators'] += 1
        if sum(p in B for p in base['frontier']) > 1:
            C['multi_root_blocks'] += 1
        if any(host[1][p] in B for p in B):
            C['blocks_with_internal_edges'] += 1
        if len(B)>1:
            C['nonsingleton_blocks'] += 1
    assert all(gcd(x,y)==1 for x,y in combinations(weights,2))
    assert base['R'] % prod(weights) == 0
    if Q is not None:
        assert prod(weights) <= Q and t < Q
    N = 1 << r
    F = tuple(prod((ratios[i] for i in range(r) if mask>>i&1),start=Fraction(1))
              for mask in range(N))
    products = tuple(prod(weights[i] for i in range(r) if mask>>i&1)
                     for mask in range(N))
    cuts = [A0 | frozenset().union(*(blocks[i] for i in range(r) if mask>>i&1))
            for mask in range(N)]
    gs = [row(A)['g'] for A in cuts]
    assert len(set(F)) == N
    alpha = old.abundance(host[1])-1
    Ds = {}
    for a,b in combinations(range(N),2):
        ratio = F[a]/F[b]
        D = abs(ratio.numerator-ratio.denominator)
        U,Z = a&~b,b&~a
        raw = products[a^b]*abs(F[U]-F[Z])
        assert raw.denominator == 1
        assert 0 < D <= raw < products[a^b]
        assert D <= alpha*products[a^b]
        assert D % gcd(gs[a],gs[b]) == 0
        assert gs[a]*gs[b] <= t*D < t*products[a^b]
        assert beta**d*gs[a]*gs[b] < t*t*products[a^b]
        Ds[a,b] = D
        C['all_pair_bounds'] += 1
        if a&b not in (a,b):
            C['incomparable_pair_bounds'] += 1
        if (a^b).bit_count()==1:
            assert D == gaps[(a^b).bit_length()-1]
            C['adjacent_block_gap_checks'] += 1
            if gcd(gs[a],gs[b])>1:
                C['noncoprime_block_adjacent_pairs'] += 1
    G = prod(gs)
    for j in range(1,r+1):
        L,Tj = 1<<j,prod(weights[:j])
        DJ = prod(Ds[a,b] for a,b in combinations(range(L),2))
        assert DJ < Tj**(L*L//4)
        assert DJ <= prod(gaps[:j])**(L//2)*Tj**(L*(L-2)//4)
        for outside in range(0,N,L):
            fiberG = prod(gs[outside+x] for x in range(L))
            assert t*DJ % fiberG == 0
            C['fiber_integer_divisibilities'] += 1
        assert (t*DJ)**(N//L) % G == 0
        assert G < t**(N//L)*Tj**(N*L//4)
        assert G <= t**(N//L)*prod(gaps[:j])**(N//2)*Tj**(N*(L-2)//4)
        assert G <= t**(N//L)*alpha**(N*(L-1)//2)*Tj**(N*L//4)
        C['all_j_mean_bounds'] += 1
        C['adjacent_gap_refinements'] += 1
        C['source_excess_refinements'] += 1
        if Q is not None:
            eps = Fraction(1,L)+Fraction(j*L,4*r)
            assert G**eps.denominator <= Q**(N*eps.numerator)
            C['actual_source_scale_mean_checks'] += 1
    # Test the arbitrary-s subset lemma without enumerating all 2^(2^r) families.
    for size in range(2,min(5,N)+1):
        candidates={tuple(range(size)),tuple(range(N-size,N)),
                    tuple(sorted(sorted(range(N),key=lambda z:gs[z],reverse=True)[:size]))}
        for inds in candidates:
            H = prod(gs[i] for i in inds)
            Dprod = prod(Ds[min(a,b),max(a,b)] for a,b in combinations(inds,2))
            assert t*Dprod % H == 0
            assert H < t*prod(weights)**(size*size//4)
            C['subset_gcd_product_checks'] += 1
    if Q is not None:
        for theta in THETAS:
            high=[a for a in range(N) if gs[a]**theta.denominator>=Q**theta.numerator]
            s=(2*theta.denominator+theta.numerator-1)//theta.numerator
            f=s*s//4
            x=Fraction(r)*(s*theta-1)/f
            j=x.numerator//x.denominator
            assert 0<=j<r
            L=1<<j
            for outside in range(0,N,L):
                members=sum(outside<=a<outside+L for a in high)
                assert members<=s-1
                C['actual_source_exponential_fibers']+=1
                if members and L>=s:
                    C['actual_source_nonempty_nontrivial_capacity_fibers']+=1
            assert len(high)*L <= (s-1)*N
            C['actual_source_exponential_tail_checks']+=1
            C['actual_source_nonempty_tail_checks']+=bool(high)
            if theta == Fraction(5,6):assert len(high)<=2
            if theta == Fraction(4,5):assert len(high)<=4
    C['block_cubes']+=1
    C['dimension_'+str(r)]+=1
    C['scope_'+scope]+=1
    C['families_with_nonsingleton_blocks']+=any(len(B)>1 for B in blocks)
    if r==1 and gs==[61,61] and weights==(259,):
        EXAMPLES['exact_E_adjacent_failure']={
            'scope':scope,'beta':beta,'d':d,'k':k,'t':t,
            'base':sorted(A0),'block':sorted(blocks[0]),'weight':259,
            'block_numerator':ratios[0].numerator,'block_gap':gaps[0],
            'g_values':gs,'base_u':base['u'],'base_delta':base['Delta'],
            'T':61,'T_squared_exceeds_t':61**2>t,'density':1,
            'is_H2':False}


def check_profile(beta,host,d,k,scope,Q=None):
    row,t,H,W=make_data(beta,host,d,k)
    roots,parents,children=host
    ideals=tuple(frozenset().union(*parts) for parts in product(*(
        tuple(old.tree_ideals(p,children)) for p in roots)))
    for A0 in ideals:
        base=row(A0)
        if Q is not None:
            n=d+H
            assert Q==beta**n+1
            assert beta**(H-base['h'])*base['u']==Q*old.abundance(A0)-beta**n
            C['genuine_source_prefix_identity_checks']+=1
            if not A0:assert base['u']==1 and base['g']==1
        frontier=base['frontier']
        # Choose a prefix within each remaining intrinsic tree, then partition
        # the nonempty root-prefixes. This covers all disjoint admissible blocks.
        for choices in product(*(tuple(old.tree_ideals(p,children)) for p in frontier)):
            selected=tuple(B for B in choices if B)
            if not selected:continue
            for blocks in partitions(selected):
                check_cube(beta,host,d,k,row,A0,blocks,scope,Q)
    C['profiles_'+scope]+=1


def relaxed_target(host,beta):
    gamma=7-beta
    W=sum(old.valuation(p+1,gamma) for p in host[1])
    for k in range(max(1,W),100):
        d=0
        while beta**(d+1)<gamma**k:d+=1
        if d>=1 and old.abundance(host[1])<Fraction(gamma**k,beta**d)<2:
            return d,k
    raise AssertionError('No finite fixture target found')


def main():
    for beta in (2,5):
        for n in range(1,37):
            try:host,d,k=old.source(beta,n)
            except ValueError:
                C['rejected_small_source_inputs']+=1
                continue
            check_profile(beta,host,d,k,'local_source',beta**n+1)
    for a,e in ((2,1),(6,1),(18,4)):
        h2,d2,k2=old.source(2,a)
        h5,d5,k5=old.source(5,e)
        assert not set(h2[1])&set(h5[1])
        P=set(h2[1])|set(h5[1])
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
        check_profile(2,h2,d2,k2,'known_exact_E_outside_H2',2**a+1)
        check_profile(5,h5,d5,k5,'known_exact_E_outside_H2',5**e+1)
        C['known_exact_E_controls']+=1
    for roots in ((7,19,31,79,127,199),(13,37,109,4999),
                  (571,37,4999),(41,37,31,4999),(13,37,4999)):
        host=old.forest(roots)
        for beta in (2,5):
            d,k=relaxed_target(host,beta)
            check_profile(beta,host,d,k,'relaxed_complete_prime_forest')
    assert EXAMPLES['exact_E_adjacent_failure']['block_gap']==61
    for key in ('actual_source_nonempty_nontrivial_capacity_fibers',):C[key]+=0
    epsilon=[]
    for r in (1,2,3,4,8,16,32,64,128,256,512,1024,4096):
        values=[(Fraction(1,2**j)+Fraction(j*2**j,4*r),j)
                for j in range(1,min(r,(4*r).bit_length())+1)]
        eps,j=min(values)
        epsilon.append({'r':r,'j':j,'epsilon':str(eps),'decimal':float(eps)})
    output={'status':'PASS','python':platform.python_version(),'sympy':sympy.__version__,
            'scope':'Finite exact checks. All disjoint admissible block families of each admitted small fixture are enumerated by root-prefix partitions. Local source closures need not extend to E/H2. Known exact E controls are outside H2. Relaxed prime forests are not true source witnesses. Counts overlap; enumeration caps are test choices only.',
            'fixture_dependency':'../boolean-cut-cancellation-20261206/audit.py',
            'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'counts':dict(sorted(C.items())),'examples':EXAMPLES,'epsilon_table':epsilon}
    Path(__file__).with_name('audit-result.json').write_text(json.dumps(output,indent=2,sort_keys=True)+'\n')
    print(json.dumps(output,indent=2,sort_keys=True))


if __name__=='__main__':main()
