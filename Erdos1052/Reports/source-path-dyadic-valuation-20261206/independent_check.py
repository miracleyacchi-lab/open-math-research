"""Independent standard-library checks of the ancestor dyadic maximum.

No primary audit imports. The universal statements are proved separately;
the finite boxes below do not impose restrictions on the theorem.
"""
from collections import Counter
from itertools import product
from math import prod, isqrt
from pathlib import Path
import hashlib
import json
import platform
import random

COUNTS=Counter()
EXAMPLES={}


def v2(value):
    assert value>0
    return (value & -value).bit_length()-1


def valuation(value,prime):
    count=0
    while value%prime==0:
        value//=prime
        count+=1
    return count


def chain(q,coefficients,exponents):
    values=[q]
    for coefficient,exponent in zip(coefficients,exponents):
        values.append(2**exponent*coefficient*values[-1]-1)
    return values


def critical(q,coefficients,initial_a=1,initial_b=1):
    a,b=initial_a,initial_b
    exponents=[0]*len(coefficients)
    gain=0
    states=[]
    for index in range(len(coefficients)-1,-1,-1):
        t=v2(a+b)
        exponents[index]=t
        next_b=(a+b)//2**t
        next_a=a*coefficients[index]
        assert a%2 and b%2 and 1<=b<=a
        assert next_b%2 and 1<=next_b<=next_a
        states.append((index,a,b,t,next_a,next_b))
        a,b=next_a,next_b
        gain+=t
    residual=a*q-b
    assert residual>0 and residual%2==0
    maximum=gain+v2(residual)
    values=chain(q,coefficients,exponents)
    assert v2(initial_a*values[-1]-initial_b)==maximum
    return tuple(exponents),maximum,states,(a,b,residual)


def check_value(q,coefficients,exponents,a,b,expected_max,critical_exponents):
    values=chain(q,coefficients,exponents)
    length=len(coefficients)
    residual=a*values[-1]-b
    assert residual>0
    observed=v2(residual)
    bound=2**length*a**(length+1)*q*prod(c**i for i,c in enumerate(coefficients,1))
    assert 2**observed<bound
    assert observed<=expected_max
    assert (observed==expected_max)==(tuple(exponents)==critical_exponents)
    sigma=sum(critical_exponents)
    assert expected_max>sigma
    if tuple(exponents)!=critical_exponents:
        assert 1<=observed<=sigma
        COUNTS['noncritical_spectrum_upper_checks']+=1
    if length:
        t=v2(a+b)
        top_h=exponents[-1]
        assert residual==2**top_h*a*coefficients[-1]*values[-2]-(a+b)
        if top_h!=t:
            assert observed==min(top_h,t)
            COUNTS['noncritical_recurrence_checks']+=1
        else:
            new_a=a*coefficients[-1]
            new_b=(a+b)//2**t
            assert 1<=new_b<=new_a and new_b%2
            assert observed==t+v2(new_a*values[-2]-new_b)
            COUNTS['critical_recurrence_checks']+=1
    COUNTS['generalized_value_bound_checks']+=1
    return observed


def exhaustive_boxes():
    ab=[(a,b) for a in (1,3,5,7) for b in range(1,a+1,2)]
    hmax=6
    for length in range(4):
        for coefficients in product((1,3,5,7),repeat=length):
            for q in range(3,20,2):
                specifications={pair:critical(q,coefficients,*pair) for pair in ab}
                maxima={pair:-1 for pair in ab}
                maximizing={pair:[] for pair in ab}
                for exponents in product(range(1,hmax+1),repeat=length):
                    for pair in ab:
                        hs,k,states,terminal=specifications[pair]
                        value=check_value(q,coefficients,exponents,*pair,k,hs)
                        if value>maxima[pair]:
                            maxima[pair]=value
                            maximizing[pair]=[exponents]
                        elif value==maxima[pair]:
                            maximizing[pair].append(exponents)
                for pair in ab:
                    hs,k,states,terminal=specifications[pair]
                    sigma=sum(hs)
                    for target in range(1,sigma+1):
                        witness=[1]*length
                        prefix=0
                        for index in range(length-1,-1,-1):
                            if target<=prefix+hs[index]:
                                remainder=target-prefix
                                witness[index]=remainder if remainder<hs[index] else hs[index]+1
                                break
                            witness[index]=hs[index]
                            prefix+=hs[index]
                        assert check_value(q,coefficients,witness,*pair,k,hs)==target
                        COUNTS['constructive_full_spectrum_witnesses']+=1
                    if all(h<=hmax for h in hs):
                        assert maxima[pair]==k and maximizing[pair]==[hs]
                        COUNTS['critical_vector_inside_box_groups']+=1
                    else:
                        assert maxima[pair]<k
                        COUNTS['critical_vector_outside_box_groups']+=1
                        if 'critical_outside_box' not in EXAMPLES:
                            EXAMPLES['critical_outside_box']={
                                'q':q,'coefficients':coefficients,'a_b':pair,
                                'box_h_max':hmax,'box_maximum':maxima[pair],
                                'critical_exponents':hs,'unrestricted_maximum':k}
                    COUNTS['exhaustive_maximum_groups']+=1
                pure_hs,pure_k,_,_=specifications[1,1]
                cross=sum(valuation(c,5) for c in coefficients)
                siblings=prod(c//5**valuation(c,5) for c in coefficients)
                weighted=prod(c**i for i,c in enumerate(coefficients,1))
                assert weighted<=5**(length*cross)*siblings**length
                assert 2**pure_k<2**length*q*5**(length*cross)*siblings**length
                COUNTS['unweighted_charge_corollary_checks']+=1


def large_exponent_controls():
    rng=random.Random(10522026120617)
    for _ in range(3000):
        length=rng.randint(1,8)
        q=2*rng.randint(1,100000)+1
        coefficients=tuple(2*rng.randint(0,10000)+1 for _ in range(length))
        a=2*rng.randint(0,1000)+1
        b=2*rng.randint(0,(a-1)//2)+1
        hs,k,_,_=critical(q,coefficients,a,b)
        arbitrary=tuple(rng.choice((1,2,3,7,31,127,1024)) for _ in range(length))
        check_value(q,coefficients,arbitrary,a,b,k,hs)
        check_value(q,coefficients,hs,a,b,k,hs)
        # Changing any one exponent away from its critical value strictly lowers it.
        index=rng.randrange(length)
        changed=list(hs)
        changed[index]+=rng.randint(1,10)
        assert check_value(q,coefficients,changed,a,b,k,hs)<k
        COUNTS['large_exponent_profiles']+=1
    for q in range(3,200,2):
        for length in range(13):
            hs,k,_,_=critical(q,(1,)*length)
            assert hs==(1,)*length and k==length+v2(q-1)
            COUNTS['pure_two_exact_maximum_checks']+=1
    hs,k,_,_=critical(7,(1,1))
    assert hs==(1,1) and k==3 and sum(hs)==2
    assert chain(7,(1,1),hs)==[7,13,25]
    prime_paths=0
    for exponents in product(range(1,33),repeat=2):
        values=chain(7,(1,1),exponents)
        if all(p>2 and p!=5 and not any(p%d==0 for d in range(2,isqrt(p)+1)) for p in values):
            assert v2(values[-1]-1)<=2
            prime_paths+=1
    COUNTS['pure_leaf_seven_prime_paths_in_finite_box']=prime_paths
    EXAMPLES['critical_composite_spectrum_gap']={
        'leaf':7,'coefficients':[1,1],'critical_exponents':[1,1],
        'critical_labels':[7,13,25],'sigma':2,'K':3,
        'integer_spectrum':[1,2,3],'prime_path_valuation_upper_bound':2,
        'finite_h_box':32,'prime_paths_found':prime_paths,
        'note':'The prime-path bound follows from uniqueness of the critical vector; no existence of a prime path in this finite box is inferred.'}


def outside_box_control():
    q,coefficients,hmax=3,(1,127),6
    hs,k,_,_=critical(q,coefficients)
    assert hs==(7,1) and k==10
    observed=[]
    for exponents in product(range(1,hmax+1),repeat=2):
        observed.append(check_value(q,coefficients,exponents,1,1,k,hs))
    assert max(observed)==7<k
    COUNTS['critical_vector_outside_box_groups']+=1
    COUNTS['targeted_outside_box_groups']+=1
    EXAMPLES['critical_outside_box']={
        'q':q,'coefficients':coefficients,'a_b':[1,1],
        'box_h_max':hmax,'box_maximum':max(observed),
        'critical_exponents':hs,'unrestricted_maximum':k,
        'note':'This targeted C=127 profile lies outside the small-coefficient exhaustive grid and explicitly exercises the outside-box condition.'}


def factor_small(n):
    primes=[]
    d=2
    while d*d<=n:
        if n%d==0:
            primes.append(d)
            while n%d==0:
                n//=d
        d=3 if d==2 else d+2
    if n>1:
        primes.append(n)
    return primes


def source_order_controls():
    for p in range(3,3001,2):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        order=p-1
        for divisor in factor_small(order):
            while order%divisor==0 and pow(2,order//divisor,p)==1:
                order//=divisor
        if order%2:
            continue
        n=order//2
        assert pow(2,n,p)==p-1
        k=v2(n)
        assert k+1<=v2(p-1)
        assert v2(p+1)<=2
        if k>=1:
            assert v2(p+1)==1
        if k>=2:
            assert k+2<=v2(p-1)
            COUNTS['sharpened_source_dyadic_order_checks']+=1
        COUNTS['source_root_order_checks']+=1
    fixtures=[
        (6,7,(1,),(1,),13),
        (10,3,(7,),(1,),41),
        (10,7,(3,),(1,),41),
        (18,7,(1,),(1,),13),
        (18,19,(1,),(1,),37),
        (18,3,(1,5),(2,1),109),
        (22,199,(1,),(1,),397),
        (22,7,(151,),(1,),2113),
        (22,19,(1,7),(3,1),2113),
    ]
    EXAMPLES['genuine_source_path_maxima']=[]
    for n,q,coefficients,exponents,root in fixtures:
        assert chain(q,coefficients,exponents)[-1]==root
        assert pow(2,n,root)==root-1
        hs,k,_,_=critical(q,coefficients)
        assert v2(root-1)<=k and v2(n)+1<=k
        EXAMPLES['genuine_source_path_maxima'].append(dict(
            source_exponent=n,leaf=q,coefficients=coefficients,actual_exponents=exponents,
            root=root,actual_v2_root_minus_one=v2(root-1),critical_exponents=hs,unrestricted_maximum=k))
        COUNTS['genuine_source_path_checks']+=1


def main():
    exhaustive_boxes()
    outside_box_control()
    large_exponent_controls()
    source_order_controls()
    result=dict(status='PASS',python=platform.python_version(),
                script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                counts=dict(sorted(COUNTS.items())),examples=EXAMPLES,
                scope='Independent standard-library exact integer checks, no primary audit imports. Exhaustive q=3,5,...,19, depth 0..3, odd C in {1,3,5,7}, h in 1..6, and odd 1<=B<=A<=7. One additional C=(1,127) profile has critical h=(7,1) outside the h<=6 box; its unrestricted maximum 10 and boxed maximum 7 are checked separately. Every valuation 1..sigma has a separately constructed first-mismatch witness, and all noncritical observations are checked to be <=sigma. Stress cases include h=1024. Nine genuine-source path fixtures are copied from the separately checked ancestry data. The unrestricted optimizer theorem concerns integer-labelled paths; its optimizing labels need not be prime. Finite regressions are not the proof of the universal theorem.')
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
