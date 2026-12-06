"""Independent deep-block weighted-code checks.

Factorization/source-closure/cut builders are copied from this agent's
source_chain_probe.py; weighted block-family enumeration and checks are new.
No primary audit is imported. Genuine one-source closures are distinguished
from paired exact E, and enumeration caps are not theorem hypotheses.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import hashlib
import json
import platform
import sympy

COUNTS=Counter()
EXAMPLES={}

@lru_cache(None)
def factor(value):
    result = {int(p): int(e) for p, e in sympy.factorint(value).items()}
    assert prod(p ** e for p, e in result.items()) == value
    assert all(sympy.isprime(p) for p in result)
    return result

def vp(value, prime):
    exponent = 0
    while value % prime == 0:
        value //= prime
        exponent += 1
    return exponent

def source(beta, n):
    gamma, q = 7 - beta, beta ** n + 1
    fs = factor(q)
    roots = sorted(p for p in fs if p not in (2, 5))
    if any(fs[p] > 1 for p in roots):
        raise ValueError('repeated_source_ordinary_factor')
    labels, parent, children, multipliers = [], [], [], []
    seen = set()

    def visit(p, ancestor):
        if p in seen:
            raise ValueError('ordinary_collision')
        seen.add(p)
        if len(seen) > 18:
            raise ValueError('node_enumeration_cap')
        row = factor(p + 1)
        kids = sorted(r for r in row if r not in (2, 5))
        if any(row[r] > 1 for r in kids):
            raise ValueError('repeated_row_ordinary_factor')
        index = len(labels)
        labels.append(p)
        parent.append(ancestor)
        children.append([])
        multipliers.append(2 ** row.get(2, 0) * 5 ** row.get(5, 0))
        for r in kids:
            children[index].append(visit(r, index))
        return index

    root_indices = [visit(p, None) for p in roots]
    own = [vp(value, beta) for value in multipliers]
    cross = [vp(value, gamma) for value in multipliers]
    direct = fs.get(gamma, 0)
    d, k = n - sum(own), direct + sum(cross)
    abundance = prod((Fraction(p + 1, p) for p in labels), start=Fraction(1))
    assert prod(roots) * gamma ** direct == q
    if d < 1 or not beta ** d < gamma ** k < 2 * beta ** d:
        raise ValueError('source_transfer_interval')
    assert Fraction(gamma ** k, beta ** d) == Fraction(q, beta ** n) * abundance
    ideal_counts = [0] * len(labels)
    for i in range(len(labels) - 1, -1, -1):
        ideal_counts[i] = 1 + prod(ideal_counts[j] for j in children[i])
    if prod(ideal_counts[i] for i in root_indices) > 4096:
        raise ValueError('ideal_enumeration_cap')
    return dict(beta=beta, gamma=gamma, n=n, Q=q, roots=roots,
                labels=labels, parent=parent, children=children,
                multipliers=multipliers, own=own, cross=cross,
                direct=direct, d=d, k=k, t=gamma ** k - beta ** d)

def cuts(host):
    labels, par, children = host['labels'], host['parent'], host['children']
    count = len(labels)
    data = {}
    for mask in range(1 << count):
        if any(mask >> i & 1 and par[i] is not None and not(mask >> par[i] & 1)
               for i in range(count)):
            continue
        left = [i for i in range(count) if not(mask >> i & 1)]
        boundary = [i for i in left if par[i] is None or mask >> par[i] & 1]
        h = sum(host['own'][i] for i in left)
        w = sum(host['cross'][i] for i in left)
        spent_h = sum(host['own']) - h
        spent_w = sum(host['cross']) - w
        v = prod(host['multipliers'][i] for i in left)
        r = prod(labels[i] for i in boundary)
        reverse = v - r
        forward = host['gamma'] ** (host['k'] - w) * r - host['beta'] ** (host['d'] + h)
        g = gcd(reverse, forward)
        assert forward >= 1 and reverse >= 0 and host['t'] % g == 0
        prefix = prod((Fraction(labels[i] + 1, labels[i]) for i in range(count) if mask >> i & 1),
                      start=Fraction(1))
        assert host['beta'] ** spent_h * forward == 1 + host['Q'] * (prefix - 1)
        assert forward + host['gamma'] ** (host['k'] - w) * reverse == host['beta'] ** h * host['t']
        data[mask] = dict(g=g, u=forward, delta=reverse, R=r, V=v,
                          H=spent_h, W=spent_w, frontier=boundary)
        COUNTS['true_source_cut_identities'] += 1
    assert data[0]['u'] == 1 and data[0]['g'] == 1
    full = (1 << count) - 1
    assert data[full]['u'] == host['t'] == data[full]['g']
    for mask, row in data.items():
        for i in row['frontier']:
            nxt = data[mask | 1 << i]
            coefficient = row['R'] // labels[i]
            assert row['delta'] - coefficient == host['multipliers'][i] * nxt['delta']
            assert row['u'] + host['gamma'] ** (host['direct'] + row['W']) * coefficient == host['beta'] ** host['own'][i] * nxt['u']
            COUNTS['true_source_one_step_recurrences'] += 1
    return data


def ratios(host, block):
    return prod((Fraction(p+1,p) for i,p in enumerate(host['labels']) if block>>i&1),
                start=Fraction(1))


def code_check(weights, selected, mu, label):
    assert mu>1
    dimension=len(weights)
    number=1<<dimension
    products=[prod(w for i,w in enumerate(weights) if mask>>i&1) for mask in range(number)]
    for a,b in combinations(selected,2):
        assert products[a^b]>mu
        COUNTS[label+'_weighted_pair_checks']+=1
    for erased in range(number):
        if products[erased]<=mu:
            retained=(number-1)^erased
            assert len({mask&retained for mask in selected})==len(selected)
            COUNTS[label+'_coordinate_projection_checks']+=1
    ball=[mask for mask in range(number) if products[mask]**2<=mu]
    translated=[{mask^center for mask in ball} for center in selected]
    union=set().union(*translated) if translated else set()
    assert len(union)==len(ball)*len(selected)<=number
    COUNTS[label+'_multiplicative_ball_checks']+=1
    size=len(selected)
    if size>=2:
        pair_product=prod(products[a^b] for a,b in combinations(selected,2))
        assert mu**(size*(size-1)//2)<pair_product<=prod(weights)**(size*size//4)
        COUNTS[label+'_nontrivial_pair_product_checks']+=1


def family_check(host,data,base,blocks):
    dimension=len(blocks)
    number=1<<dimension
    factors=[ratios(host,block) for block in blocks]
    weights=[f.denominator for f in factors]
    assert all(w>1 for w in weights)
    for i,block in enumerate(blocks):
        consumed=[host['labels'][j] for j in data[base]['frontier'] if block>>j&1]
        assert prod(consumed)==weights[i]
        for j in range(i):
            assert gcd(weights[i],weights[j])==1
            assert gcd(weights[i],factors[j].numerator)==1
            assert gcd(weights[j],factors[i].numerator)==1
    assert data[base]['R']%prod(weights)==0
    assert prod(weights)<=data[base]['R']<=host['Q']
    cube=[]
    values=[]
    for word in range(number):
        mask=base
        for i,block in enumerate(blocks):
            if word>>i&1:
                mask|=block
        assert mask in data
        cube.append(data[mask]['g'])
        values.append(prod((f for i,f in enumerate(factors) if word>>i&1),start=Fraction(1)))
    assert len(set(values))==number
    t,beta_power=host['t'],host['beta']**host['d']
    differences={}
    for a,b in combinations(range(number),2):
        ratio=values[a]/values[b]
        difference=abs(ratio.numerator-ratio.denominator)
        assert difference>0
        differences[a,b]=difference
        weight=prod(w for i,w in enumerate(weights) if (a^b)>>i&1)
        assert difference<weight
        assert beta_power*difference<t*weight
        assert difference%gcd(cube[a],cube[b])==0
        assert cube[a]*cube[b]<t*weight
        assert beta_power*cube[a]*cube[b]<t*t*weight
        COUNTS['all_pair_weighted_gap_checks']+=1
        if (a^b).bit_count()==1:
            COUNTS['block_adjacent_pairs']+=1
            COUNTS['block_adjacent_pairs_with_nontrivial_gcd']+=gcd(cube[a],cube[b])>1
    moduli=set(cube)
    moduli.update(gcd(a,b) for a,b in combinations(cube,2))
    for modulus in sorted(m for m in moduli if m>1):
        selected=[i for i,g in enumerate(cube) if g%modulus==0]
        code_check(weights,selected,Fraction(beta_power*modulus,t),'common_modulus')
    for threshold in sorted(set(cube)):
        selected=[i for i,g in enumerate(cube) if g>=threshold]
        mu=Fraction(beta_power*threshold**2,t**2)
        COUNTS['all_observed_tail_thresholds']+=1
        if mu>1:
            code_check(weights,selected,mu,'large_g_tail')
            COUNTS['large_g_tail_nontrivial_families']+=len(selected)>=2
    sorted_positions=sorted(range(dimension),key=lambda i:weights[i])
    total_g=prod(cube)
    for j in range(1,dimension+1):
        positions=sorted_positions[:j]
        length=1<<j
        chosen_product=prod(weights[i] for i in positions)
        assert chosen_product**dimension<=prod(weights)**j
        local_values=[prod((factors[position] for bit,position in enumerate(positions) if word>>bit&1),
                           start=Fraction(1)) for word in range(length)]
        collision_product=1
        for a,b in combinations(range(length),2):
            ratio=local_values[a]/local_values[b]
            collision_product*=abs(ratio.numerator-ratio.denominator)
        # All pairs count: unlike singleton rows, adjacent differences need not be 1.
        assert collision_product<=chosen_product**(length*length//4)
        assert (t*collision_product)**(number//length)%total_g==0
        assert total_g<=t**(number//length)*chosen_product**(number*length//4)
        alpha=Fraction(1,length)+Fraction(j*length,4*dimension)
        for numerator,denominator,name in ((1,4,'one_fourth'),(1,2,'one_half'),(4,5,'four_fifths'),(5,6,'five_sixths')):
            size=sum(g**denominator>=host['Q']**numerator for g in cube)
            assert Fraction(size*numerator,number*denominator)<=min(Fraction(1),alpha)
            COUNTS['mean_tail_checks_'+name]+=1
            COUNTS['mean_tail_nonempty_'+name]+=size>0
        COUNTS['general_block_mean_product_checks']+=1
    for numerator,denominator,name in ((1,4,'one_fourth'),(1,2,'one_half'),(4,5,'four_fifths'),(5,6,'five_sixths')):
        size=(2*denominator+numerator-1)//numerator
        f=size*size//4
        j=dimension*(size*numerator-denominator)//(denominator*f)
        assert 0<=j<dimension
        coordinate_mask=sum(1<<i for i in sorted_positions[:j])
        high={i for i,g in enumerate(cube) if g**denominator>=host['Q']**numerator}
        assert len(high)*(1<<j)<=number*(size-1)
        for outside in range(number):
            if outside&coordinate_mask:
                continue
            in_fiber=[i for i in high if i&((number-1)^coordinate_mask)==outside]
            assert len(in_fiber)<=size-1
            COUNTS['exponential_fibers_'+name]+=1
            COUNTS['exponential_nonempty_fibers_'+name]+=bool(in_fiber)
            COUNTS['exponential_capacity_vacuous_'+name]+=(1<<j)<size
            COUNTS['exponential_nonempty_nontrivial_'+name]+=bool(in_fiber) and (1<<j)>=size
        COUNTS['exponential_cube_bounds_'+name]+=1
    COUNTS['dimension_'+str(dimension)+'_families']+=1
    COUNTS['families_with_multivertex_block']+=any(block.bit_count()>1 for block in blocks)
    COUNTS['families_with_multiroot_block']+=any(sum(block>>i&1 for i in data[base]['frontier'])>1 for block in blocks)
    COUNTS['deep_block_families']+=1


def all_families(host,data):
    for base in data:
        additions=sorted(mask^base for mask in data if mask!=base and mask&base==base)
        def recurse(start,occupied,chosen):
            for index in range(start,len(additions)):
                block=additions[index]
                if block&occupied:
                    continue
                family=chosen+[block]
                family_check(host,data,base,family)
                recurse(index+1,occupied|block,family)
        recurse(0,0,[])


def boundary_example(host,data):
    assert host['beta']==2 and host['n']==18
    remaining={7,19,37}
    base=sum(1<<i for i,p in enumerate(host['labels']) if p not in remaining)
    block=sum(1<<i for i,p in enumerate(host['labels']) if p in remaining)
    end=base|block
    fraction=ratios(host,block)
    assert fraction==Fraction(320,259)
    assert data[base]['u']==2379 and data[base]['delta']==61
    assert data[base]['g']==data[end]['g']==host['t']==61
    assert abs(fraction.numerator-fraction.denominator)==61
    assert data[base]['g']*data[end]['g']>host['t']
    assert 61**2>host['t']
    EXAMPLES['genuine_exact_E_deep_block_adjacency_boundary']={
        'a':18,'e':4,'beta':2,'source_Q':host['Q'],'t':61,
        'base_cut':sorted(p for p in host['labels'] if p not in remaining),
        'block':sorted(remaining),'consumed_base_roots':[7,37],
        'block_factor_numerator':320,'block_factor_denominator':259,
        'reduced_numerator_difference':61,'g_cube':[61,61],
        'threshold':61,'large_g_count':2,'cube_size':2,
        'effective_mu':64,
        'conclusion':'The singleton-row adjacency coprimality, sqrt(t) mean, and half-density shortcut fail for a deep block. The general weighted-code inequality remains valid.'}


def main():
    hosts={}
    for beta,n in ((2,2),(2,6),(2,10),(2,18),(2,22),(5,1),(5,2),(5,4)):
        host=source(beta,n)
        data=cuts(host)
        all_families(host,data)
        hosts[beta,n]=host
        if (beta,n)==(2,18):
            boundary_example(host,data)
        COUNTS['genuine_source_profiles']+=1
    for a,e in ((2,1),(6,1),(18,4)):
        ordinary=hosts[2,a]['labels']+hosts[5,e]['labels']
        assert len(set(ordinary))==len(ordinary)
        assert ((2**a+1)*(5**e+1)*prod(p+1 for p in ordinary)
                ==2**(a+1)*5**e*prod(ordinary))
        COUNTS['known_exact_E_controls_outside_H2']+=1
    for name in ('one_fourth','one_half','four_fifths','five_sixths'):
        for prefix in ('exponential_nonempty_fibers_','exponential_nonempty_nontrivial_',
                       'exponential_capacity_vacuous_','mean_tail_nonempty_'):
            COUNTS[prefix+name]+=0
    result={
        'status':'PASS','python':platform.python_version(),'sympy':sympy.__version__,
        'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope':'All disjoint nonempty base-admissible block families over every ideal of eight genuine source closures are enumerated. All pair gaps include incomparable cube vertices. Complete source/cut builders are copied from this agent\'s source_chain_probe.py; the block-family checker is separate and imports no primary audit. Single-source fixtures need not complete to E/H2; three exact-E controls lie outside H2. Finite fixtures are not a proof of the general theorem. Counts overlap.',
        'counts':dict(sorted(COUNTS.items())),'examples':EXAMPLES}
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
