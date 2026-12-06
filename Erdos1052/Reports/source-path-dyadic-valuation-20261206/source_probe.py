"""Exact low-leaf ancestry probe for genuine binary sources.

Source/factorization builders are copied from this agent's source_chain_probe.py.
New ancestry and order checks are independent of the parent audit. One-root
source divisibility is explicitly distinguished from complete-source admission.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import prod,gcd
from pathlib import Path
import hashlib
import json
import platform
import signal
import sympy

COUNTS=Counter()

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


class Deadline(Exception):
    pass


def expired(signum, frame):
    raise Deadline('exact order factorization deadline')


@lru_cache(None)
def order_two(prime):
    assert prime>2 and sympy.isprime(prime)
    order=prime-1
    for divisor in factor(prime-1):
        while order%divisor==0 and pow(2,order//divisor,prime)==1:
            order//=divisor
    assert pow(2,order,prime)==1
    assert all(pow(2,order//divisor,prime)!=1 for divisor in factor(order))
    return order


def source_paths(exponent):
    host=source(2,exponent)
    labels,parents,children=host['labels'],host['parent'],host['children']
    paths=[]
    for leaf in range(len(labels)):
        if children[leaf]:
            continue
        reverse=[leaf]
        while parents[reverse[-1]] is not None:
            reverse.append(parents[reverse[-1]])
        indices=list(reversed(reverse))
        edges=[]
        multiplier,defect=1,0
        for position,index in enumerate(indices[:-1]):
            nxt=indices[position+1]
            sides=[labels[j] for j in children[index] if j!=nxt]
            cofactor=prod(sides)
            coefficient=host['multipliers'][index]*cofactor
            assert labels[index]+1==coefficient*labels[nxt]
            defect+=multiplier
            multiplier*=coefficient
            edges.append(dict(parent=labels[index],child=labels[nxt],
                own_two_charge=host['own'][index],cross_five_charge=host['cross'][index],
                smooth_multiplier=host['multipliers'][index],side_children=sides,
                side_child_product=cofactor,full_affine_coefficient=coefficient))
        root=labels[indices[0]]
        leaf_label=labels[leaf]
        assert root==multiplier*leaf_label-defect
        root_order=order_two(root)
        assert root_order%2==0 and exponent%(root_order//2)==0
        assert (exponent//(root_order//2))%2==1
        assert pow(2,exponent,root)==root-1
        assert vp(root+1,2)<=2
        if exponent%2==0:
            assert vp(root+1,2)==1
        nodes=[dict(label=labels[i],order_of_two=order_two(labels[i]),
                    own_two_charge=host['own'][i],cross_five_charge=host['cross'][i])
               for i in indices]
        paths.append(dict(root=root,leaf=leaf_label,path=[labels[i] for i in indices],
            nodes=nodes,edges=edges,root_order=root_order,
            root_is_primitive_for_exponent=(root_order==2*exponent),
            leaf_order=order_two(leaf_label),
            path_cross_five_charge_including_leaf=sum(host['cross'][i] for i in indices),
            affine_multiplier=multiplier,affine_defect=defect))
        COUNTS['genuine_source_leaf_paths']+=1
    return dict(exponent=exponent,source=2**exponent+1,roots=host['roots'],
                direct_five_charge=host['direct'],forest_five_charge=sum(host['cross']),
                total_cross_X=host['k'],paths=paths)


def pure_ladder(leaf):
    order=order_two(leaf)
    forced=(leaf-1)*2**order+1
    assert forced>leaf and forced%leaf==0
    p=leaf
    chain=[p]
    for step in range(1,order+1):
        p=2*p-1
        if p in (2,5) or not sympy.isprime(p):
            first_failure=dict(step=step,label=p,forbidden_ordinary_prime=p in (2,5),
                               factorization=factor(p))
            break
        chain.append(p)
    assert len(chain)-1<order
    COUNTS['pure_ladder_exact_controls']+=1
    return dict(leaf=leaf,order_of_two=order,prime_ordinary_ladder=chain,
                first_failure=first_failure,
                guaranteed_composite_step=order,guaranteed_divisor=leaf,
                guaranteed_composite_label=str(forced))


def direct_five_charge(minimal_source_exponent):
    if minimal_source_exponent%4!=2:
        return 0
    return 1+vp(minimal_source_exponent//2,5)


def inherited_source_conflict(leaf,n):
    if leaf==3 and n%2:
        assert pow(2,n,3)==2
        return dict(kind='source_root_3_and_descendant_3',prime=3,
                    excludes_all_odd_multiples_of_minimal_n=True)
    if pow(2,n,809)==808:
        assert sympy.isprime(809) and factor(810)[3]==4
        return dict(kind='forced_source_root_with_repeated_ordinary_child',
                    forced_root=809,row=810,repeated_prime=3,multiplicity=4,
                    excludes_all_odd_multiples_of_minimal_n=True)
    if pow(2,n,13)==12 and pow(2,n,41)==40:
        assert (13+1)%7==0 and (41+1)%7==0
        return dict(kind='two_forced_source_roots_supply_7',forced_roots=[13,41],
                    repeated_prime=7,excludes_all_odd_multiples_of_minimal_n=True)
    return None


def variable_depth_one(leaves):
    witnesses=[]
    for leaf in leaves:
        for charge in range(1,49):
            parent=2**charge*leaf-1
            if parent in (2,5) or not sympy.isprime(parent):
                continue
            order=order_two(parent)
            if charge>=3:
                assert parent%8==7 and order%2==1
                COUNTS['large_root_own_charge_excluded_by_odd_order']+=1
            if order%2==0:
                assert charge<=2
                n=order//2
                assert pow(2,n,parent)==parent-1
                try:
                    entire=source(2,n)
                    status='admitted_complete_source'
                except ValueError as exc:
                    status='complete_source_rejected:'+str(exc)
                witnesses.append(dict(leaf=leaf,root=parent,root_two_charge=charge,
                    root_order=order,minimal_source_exponent=n,complete_source_status=status))
            COUNTS['depth_one_prime_tree_candidates']+=1
    return witnesses


def variable_depth_two(leaves):
    witnesses=[]
    for leaf in leaves:
        leaf_cross=vp(leaf+1,5)
        assert (leaf+1)//(2**vp(leaf+1,2)*5**leaf_cross)==1
        for internal_charge in range(1,49):
            middle=2**internal_charge*leaf-1
            if middle in (2,5) or not sympy.isprime(middle):
                continue
            for root_charge in (1,2):
                root=2**root_charge*middle-1
                if root in (2,5) or root==leaf or not sympy.isprime(root):
                    continue
                try:
                    signal.setitimer(signal.ITIMER_REAL,3)
                    order=order_two(root)
                except Deadline:
                    COUNTS['depth_two_order_timeout']+=1
                    continue
                finally:
                    signal.setitimer(signal.ITIMER_REAL,0)
                COUNTS['depth_two_complete_prime_chains']+=1
                if order%2:
                    COUNTS['depth_two_root_divisibility_rejected_odd_order']+=1
                    continue
                n=order//2
                assert pow(2,n,root)==root-1
                assert (root+1)==2**root_charge*middle
                assert (middle+1)==2**internal_charge*leaf
                status='not_checked_full_source_exponent_above_80'
                conflict=inherited_source_conflict(leaf,n)
                if n<=80:
                    try:
                        entire=source(2,n)
                        status='admitted_complete_source'
                    except ValueError as exc:
                        status='complete_source_rejected:'+str(exc)
                if conflict is not None:
                    status='complete_source_rejected_by_explicit_inherited_certificate'
                    COUNTS['depth_two_inherited_source_rejection_certificates']+=1
                witnesses.append(dict(leaf=leaf,middle=middle,root=root,
                    root_two_charge=root_charge,internal_two_charge=internal_charge,
                    ordinary_side_cofactors=[1,1],path_cross_five_charge=leaf_cross,
                    root_order=order,minimal_source_exponent=n,
                    minimal_source_direct_five_charge=direct_five_charge(n),
                    direct_plus_tree_cross_charge=direct_five_charge(n)+leaf_cross,
                    complete_source_status=status,
                    inherited_source_conflict=conflict,
                    scope='Complete isolated prime chain plus exact divisibility root|(2^n+1); not a claimed full source or exact-E solution.'))
    return sorted(witnesses,key=lambda row:row['root_order'])


def unexpanded_path_progression():
    assert gcd(6877,14440)==1
    examples=[]
    for index in range(200):
        p=6877+14440*index
        if not sympy.isprime(p):
            continue
        order=order_two(p)
        n=order//2
        cofactor=(p+1)//38
        assert p%8==5 and p%5==2 and p%361==18
        assert p+1==2*19*cofactor and vp(p+1,19)==1 and vp(p+1,5)==0
        assert order%4==0 and order%8!=0 and order%5!=0
        assert n%4==2 and n%5!=0 and pow(2,n,p)==p-1
        assert pow(2,n,5)==4 and pow(2,n,25)!=24
        examples.append(dict(index=index,root=p,unexpanded_side_cofactor=cofactor,
                             root_order=order,minimal_source_exponent=n,
                             direct_five_charge=1,selected_path_five_charge=1))
        if len(examples)==6:
            break
    COUNTS['unexpanded_progression_prime_controls']=len(examples)
    return dict(residue=6877,modulus=14440,selected_leaf=19,examples=examples,
                scope='Only an unexpanded one-edge path with arbitrary side cofactor. No squarefreeness, complete side forest, bounded total forest cross charge, or actual source admission is asserted.',
                dirichlet_reference='https://math.mit.edu/classes/18.785/2018fa/LectureNotes18.pdf, Theorem 18.1')


def main():
    signal.signal(signal.SIGALRM,expired)
    leaves=(3,7,19,199)
    paths=[source_paths(n) for n in (2,6,10,18,22)]
    ladders=[pure_ladder(leaf) for leaf in (3,7,19,31,79,127,199)]
    depth_one=variable_depth_one(leaves)
    depth_two=variable_depth_two(leaves)
    progression=unexpanded_path_progression()
    result=dict(status='PASS',python=platform.python_version(),sympy=sympy.__version__,
                script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                counts=dict(COUNTS),genuine_binary_source_paths=paths,
                pure_multiplier_two_ladders=ladders,
                variable_depth_one_root_divisibility_candidates=depth_one,
                variable_depth_two_root_divisibility_candidates=depth_two,
                unexpanded_path_progression=progression,
                scope='Exact finite ancestry and multiplicative-order calculations. Source builders are copied from this agent\'s source_chain_probe.py, not imported from a primary audit. Variable internal charges are tested through 48 only. Isolated complete prime chains with a verified root divisor of 2^n+1 are distinguished from full-source admission. No infinite prime family, uniform root-order bound, or H2 conclusion is inferred from the finite search.')
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':result['status'],'counts':dict(COUNTS),
                      'depth_two_candidates':depth_two,'script_sha256':result['script_sha256']},indent=2))


if __name__=='__main__':
    main()
