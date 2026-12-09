from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import prod


def divisors_of_squarefree(R):
    return [(prod(S), (-1)**(len(R)-len(S)))
            for k in range(len(R)+1) for S in combinations(R,k)]


def chi(v):
    return 1 if v % 8 in (1,7) else -1


def A(v, eps):
    assert v % 2
    return 2**v + eps*2**((v+1)//2) + 1


def check():
    count = Counter()
    # Signed factors and their transport. All arithmetic exact.
    for v in range(1, 52, 2):
        for eps in (-1, 1):
            assert A(v,eps)>0
            assert A(v,1)*A(v,-1)==2**(2*v)+1
            for r in (1,3,5,7,9,11,13,15,17,19):
                assert A(v*r,eps*chi(r))%A(v,eps)==0
                count['signed_transport'] += 1
    for v in range(3,204,2):
        x=Q(1,2**((v-1)//2))
        for eps in (-1,1):
            z=Q(A(v,eps),2**v)
            assert z==1+eps*x+x*x/2
            assert 1-x<=z<=1/(1-x)
            assert 1-x<=1/z<=1/(1-x)
            count['factor_envelopes'] += 1
    # Check the same exact integer signed Möbius products on finite samples.
    Rs=list(combinations((3,5,7,11,13,17,19),2)) + [(5,7,11,13),(3,7,11,13)]
    for R in Rs:
        ds=divisors_of_squarefree(R)
        degree=prod(p-1 for p in R)
        signed=[]
        for eps in (-1,1):
            z=Q(1)
            for v,mu in ds:
                z*=Q(A(v,eps*chi(v)))**mu
            assert z.denominator==1 and z>=1
            signed.append(z)
        qd=Q(1)
        for v,mu in ds:
            qd*=Q(4**v+1)**mu
        assert qd==signed[0]*signed[1]
        f=qd/2**(2*degree)
        q=R[0];y=Q(1,4**q)
        assert Q(5,8)<f<Q(5,4)
        F=Q(5,4)/f
        assert 1<F<=(1+y)/(1-y/15)
        if q>=7:
            x=Q(1,2**((q-1)//2))
            # At least one signed factor is too large for the forced target.
            e=-chi(q)
            assert signed[(e+1)//2]/2**degree > (Q(1,2) if e==-1 else Q(5,2))
            lo=signed[0]/2**degree
            hi=lo*F
            assert Q(5,16)<lo<=hi<Q(5,8)
        if q==5:
            lo=signed[0]/2**degree
            hi=lo*F
            assert Q(5,16)<lo<=hi<Q(1,2)
        count['signed_packet_profiles']+=1
    # Prove the stated worst-case numerical inequalities for q>=7 and q=5.
    for q in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61):
        x=Q(1,2**((q-1)//2)); y=Q(1,4**q)
        assert (1+y)*(1-y/15)>1
        assert Q(5,4)*(1-y/15)/(1+y)>Q(5,8)
        assert (1-3*x/4)/(1-x+x*x/2)>1
        if q>=7:
            S=Q(3,2)*x if q==7 else 2*x
            assert S<=Q(3,16)
            assert (1-S)/2>Q(5,16)
            assert (1+y)/((1-y/15)*2*(1-S))<Q(5,8)
        count['envelope_controls']+=1
    assert Q(5,16)<Q(1,2)*Q(13,16)/Q(41,32)
    assert Q(1,2)/(Q(41,32)*Q(13,16)) * (1+Q(1,1024))/(1-Q(1,15360))<Q(1,2)
    count['q5_exact_thresholds']+=2
    # q=3: direct supply collision, finite leaf restrictions, all-size tail caps.
    assert (2**6+1)%13==0 and (2**10+1)%41==0
    assert (13+1)%7==0 and (41+1)%7==0
    assert 319==11*29 and 2047==23*89 and 253==11*23 and 1261==13*97
    assert 2**9-1==7*73
    S=Q(1,15360);lo=Q(65,64)*(1-S);hi=Q(65,64)/(1-S)
    assert 1/(hi-1)>63
    assert Q(512,507)*Q(3072,3071)*Q(640,639)<lo
    assert Q(80,79)*Q(128,127)>hi
    assert Q(160,157)>hi
    assert Q(2560,2523)*Q(3072,3071)<lo
    assert Q(1280,1263)*Q(3072,3071)<lo
    count['q3_exact_thresholds']+=6
    # Nonbase charge-one count for a=2u.
    x=Q(1,64);S=x/(1-x*x)
    assert 1-S>Q(5,8) and 2/(1-S)<Q(5,2)
    assert Q(5,4)*(1-S)>Q(6,5)
    assert Q(4,5)*Q(59,60)>Q(5,8)
    assert Q(4,5)*Q(60,59)<1
    assert Q(5,4)/(Q(4,5)*Q(60,59))>Q(6,5)
    assert Q(6,5)**4>2
    count['charge_one_budget_controls']+=7
    for k,v in sorted(count.items()): print(f'{k}={v}')
    print('TOTAL_CONTROL_GROUPS='+str(sum(count.values())))
    print('PASS')


if __name__=='__main__':check()
