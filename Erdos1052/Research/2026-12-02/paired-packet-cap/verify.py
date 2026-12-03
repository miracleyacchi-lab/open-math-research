"""Independent integer verifier for audit.py output (does not import audit.py)."""
import json
from pathlib import Path
from math import isqrt
from fractions import Fraction
from random import Random


def isprime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def exact_normal(a,b):
    # Independent rational normalization using cross multiplication.
    while a<b: a*=2
    while a>=2*b:b*=2
    return a,b


def check_caps(rows):
    for row in rows:
        b,q,C,M,R=(row[k] for k in ('b','anchor_q','charge_difference_cap','bad_pair_cap','R'))
        assert isprime(q) and q%2
        g=Fraction(row['gap'])
        num=(5**b+1)**q; den=5**(b*q)+1
        assert g>0
        for c in range(-C,C+1):
            a,z=num,den
            if c<0:a*=5**(-c)
            else:z*=5**c
            a,z=exact_normal(a,z)
            assert z<a<2*z
            assert Fraction(a-z,a)>=g
            assert Fraction(2*z-a,2*z)>=g
        assert Fraction(2*q*5**b,5**(b*R)*(5**b-1))<=g/2
        k=row['large_other_prime_count_cap']
        # A contrary value k+1 gives enough disjoint good pairs to exceed budget.
        assert (2**(k+1)-1-M)*g>=2*(q-1)
        small=sum(isprime(p) and p%2 and p!=q for p in range(3,R))
        assert row['omega_cap']==1+small+k
    return len(rows)


def anchor(row):
    q,b=row['q'],row['b']; assert (q,b)==(653,4) and isprime(q)
    U=Fraction(row['U0']); assert U==Fraction(767725404160,576249850323)
    H=row['Q_bit_length']; z=5**(b*q)+1; base=5**b+1
    # Q need not be factored or materialized as a quotient.
    assert z%base==0 and (1<<(H-1))*base<z<(1<<H)*base
    Fq=Fraction((1<<H)*base,z)
    assert 1<Fq<=U
    assert 2*(U/Fq-1)<Fraction(row['pair_cost_lower'])==Fraction(1,5216)
    assert 2*(U/Fq-1)<Fraction(1,10000)
    H2=row['Q2_bit_length']; zz=5**(b*q*q)+1
    assert (1<<(H2-1))*z<zz<(1<<H2)*z
    assert (1<<H2)*z*U.denominator>zz*U.numerator
    # Independent cap for the 31->61->487 path.
    assert 61+1==2*31 and 487+1==8*61
    assert 973==7*139
    assert 8*487-1==3895<14*487-1
    v=Fraction(32,31)*Fraction(62,61)*Fraction(488,487)*Fraction(3896,3894)
    assert v>=max(Fraction(28,27),Fraction(224,213))
    U1=Fraction(45760,36771)*v*Fraction(64,63)*Fraction(3072,3071)
    assert U1==Fraction(row['U1']) and Fq>U1
    assert row['conditional_e_cap']==4*q
    return {'old_envelope_pair_cap_confirmed':True,'refined_pure_envelope_exclusion_confirmed':True}


def recurrence_check():
    rng=Random(1052);n=0
    for b in (1,2,4):
        for q in (3,5,7,11,13):
            for _ in range(100):
                j=rng.randint(1,3);d=b*(q-1)*q**(j-1);d2=d*q
                # synthetic integer charges and deficits, not exact forests
                t1=rng.randint(0,d-1);t2=rng.randint(0,d2-1)
                H1=(5**(d-t1)).bit_length(); H2=(5**(d2-t2)).bit_length()
                a=Fraction(2**H1,5**(d-t1));c=Fraction(2**H2,5**(d2-t2))
                z=H2-q*H1;w=t2-q*t1
                assert c/a**q==Fraction(2)**z*Fraction(5)**w
                if w==0 and z==0: assert c==a**q
                else: assert c!=a**q
                n+=1
    return n


def main():
    j=json.loads(Path(__file__).with_name('verification.json').read_text())
    out={'status':'INDEPENDENT_PAIRED_PACKET_CAP_CERTIFICATES_ACCEPTED',
         'cap_rows_checked':check_caps(j['explicit_omega_caps']),
         'anchored_pure_example':anchor(j['anchored_pure_example']),
         'independent_multiplicative_recurrence_controls':recurrence_check(),
         'note':'Finite arithmetic regressions and exact example, not Lean or unconditional H2.'}
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
