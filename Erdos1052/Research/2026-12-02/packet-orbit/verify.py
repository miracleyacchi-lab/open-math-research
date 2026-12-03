"""Independent verifier. Uses direct atanh log(5), not log(5/4)."""
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

j=json.loads(Path('verification.json').read_text())
P=4608
D=1<<P

def log_bounds(num,den):
    # ln((den+num)/(den-num)) via atanh series; rational tail < 1/D.
    assert 0<num<den
    a,b=num,den
    s=0;k=0
    # geometric tail <= 2*r^(2k+1)/(1-r^2)
    while 2*D*a*den*den>=b*(den*den-num*num):
        s+=(2*D*a)//((2*k+1)*b)
        k+=1;a*=num*num;b*=den*den
    return F(s,D),F(s+k+1,D),k
l2,u2,n2=log_bounds(1,3)
l5,u5,n5=log_bounds(2,3)
a,b=l5/u2,u5/l2
assert 2<a<b<3
priorl=F(int(j['alpha_lo']),1<<j['bits']);prioru=F(int(j['alpha_hi']),1<<j['bits'])
assert priorl<=a<=b<=prioru

base={1:F(4,3),2:F(16,13),4:F(320,313)}
budget={1:F(3,5),2:F(3,4),4:F(1)}
for z in base:
    # 2 / base < 2^budget; sum circle errors <1.
    r=2/base[z];v=budget[z]
    assert r**v.denominator<2**v.numerator
    assert r*(1+F(1,5**z))<2

def orbit_range(z,q,i):
    d=z*(q-1)*q**(i-1)
    l,u=d*a,d*b
    assert l.numerator//l.denominator==u.numerator//u.denominator
    f=l.numerator//l.denominator
    return l-f,u-f

def packet_gap(z,q,i):
    m=z*q**(i-1);d=(q-1)*m
    corr=F(1,D) if m>=P else F(2,5**m)
    l,u=d*a-corr,d*b
    A=l.numerator//l.denominator;B=u.numerator//u.denominator
    return max(F(0),B+1-u) if A==B and u!=B else F(0)

cnt=0;edges=0;groups=0;rows=set();pc=0
for r in j['rows']:
    z,q=r['b'],r['q']; assert z in base and q>=3 and q<=97 and q%2 and all(q%k for k in range(2,isqrt(q)+1))
    assert (z,q) not in rows;rows.add((z,q))
    for ms,cert in r['bounded_mixed_packets'].items():
        M=int(ms);N=cert['first_certified_N'];assert N>M and cert['max_exponent']==N-1
        gaps=[packet_gap(z,q,i) for i in range(1,N+1)]
        total=sum(sorted(gaps)[:N-M],F(0))
        assert total>=budget[z]
        cnt+=1
    for ms,cert in r['distinct_charges'].items():
        m=int(ms);N=cert['first_certificate_N'];assert cert['max_exponent']==N-1
        sep=F(cert['separation']);gs=cert['groups'];seen=set()
        assert len(gs)*sep>=1
        for g in gs:
            assert len(g)==m+1 and all(1<=i<=N and i not in seen for i in g) and len(set(g))==len(g)
            seen.update(g)
            intervals=sorted(orbit_range(z,q,i) for i in g)
            # Unlike generator's pairwise distance calculation, verify consecutive gaps
            # including wraparound. These imply pairwise circular separation.
            assert intervals[0][0]+1-intervals[-1][1]>=sep
            for A,B in zip(intervals,intervals[1:]):assert B[0]-A[1]>=sep
            edges+=len(g);groups+=1
        cnt+=1
    for i in range(1,5):
        m=z*q**(i-1)
        if m*q>20000:break
        # Independent alternating geometric series for Q, not division.
        x=5**m
        G=1
        for _ in range(q-1):G=x*G-1 if _%2==0 else x*G+1
        assert (x+1)*G==x**q+1
        L,U=(q-1)*m*a-F(2,5**m),(q-1)*m*b
        fl=L.numerator//L.denominator;fu=U.numerator//U.denominator
        if fl==fu and U!=fu:
            assert G.bit_length()==fu+1;pc+=1
expected={(z,q) for z in base for q in range(3,98,2) if all(q%d for d in range(2,isqrt(q)+1))}
assert rows==expected
print(json.dumps({'status':'INDEPENDENT_PACKET_ORBIT_CERTIFICATES_ACCEPTED','rows':len(rows),'caps':cnt,'separated_groups':groups,'circular_adjacent_gaps_checked':edges,'packet_ceiling_controls':pc,'independent_series_terms':[n2,n5]},sort_keys=True,indent=2))
