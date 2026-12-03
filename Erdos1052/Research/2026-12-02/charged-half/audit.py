"""Generate exact finite certificates after the all-exponent charged-half cap.
No probable-prime classification. Python standard library only.
"""
from collections import Counter
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import json


def primes_below(n):
    sieve=bytearray(b'\x01')*n; sieve[0:2]=b'\x00\x00'
    for p in range(2,isqrt(n-1)+1):
        if sieve[p]: sieve[p*p:n:p]=b'\x00'*((n-1-p*p)//p+1)
    return [p for p in range(2,n) if sieve[p]]


def peel(p):
    z=p+1; h=t=0
    while z%2==0: z//=2; h+=1
    while z%5==0: z//=5; t+=1
    return h,t,z


def generate():
    rows=[list(map(int,l.split())) for l in Path('periods.tsv').read_text().splitlines()]
    assert [r[0] for r in rows]==list(range(2,13))
    assert all(D==5**T and P==4*D//5 and 1<=gap<=P for T,D,P,c,gap in rows)
    Wmax=12; K=(2*5**Wmax).bit_length()
    cap=2*(K+20+sum(r[4]-1 for r in rows))-1
    primes=primes_below(20000); outcomes=[]; totals=Counter()
    for s in range(7,cap+1,2):
        if s%5==0: continue
        m=(s-1)//2; eps=1 if m%4 in (0,3) else -1
        raw=2**s+eps*2**(m+1)+1
        assert raw%5==0 and raw%25!=0
        p=raw//5; W=1; chain=[]; result=None
        while p>1:
            chain.append(p); totals['chain_vertices']+=1
            if p%3!=1:
                result={'kind':'mod3','p':p};break
            if p in (2,5) or p%2==0:
                result={'kind':'nonordinary','p':p};break
            r=next((r for r in primes if r<p and p%r==0),None)
            if r is not None:
                result={'kind':'composite','p':p,'divisor':r};break
            h,t,p1=peel(p); W+=t
            if W>Wmax:
                result={'kind':'over_budget','p':p,'W':W};break
            p=p1
        if result is None:
            if all(all(p%r for r in range(2,isqrt(p)+1)) for p in chain):
                result={'kind':'local_prime_chain','chain':chain,'W':W}
            else: raise AssertionError('unclassified candidate')
        totals[result['kind']]+=1
        outcomes.append({'s':s,'chain':chain,'result':result})
    # Fully close the only local survivor using the opposite source.
    # D2 exact forest at a=22, ordinary roots 397 and 2113.
    data={397:(1,0,[199]),199:(3,2,[]),2113:(1,0,[7,151]),7:(3,0,[]),151:(3,0,[19]),19:(2,1,[])}
    assert 2**22+1==5*397*2113
    assert len(set(q for h,t,cs in data.values() for q in cs))==sum(len(cs) for h,t,cs in data.values())
    for p,(h,t,cs) in data.items():
        assert all(p%r for r in range(2,isqrt(p)+1)) and p%3==1
        assert p+1==2**h*5**t*prod(cs)
    X=1+sum(t for h,t,cs in data.values());Y=22-sum(h for h,t,cs in data.values())
    assert (X,Y)==(4,9)
    assert 2**Y<5**X<2**(Y+1)
    U=Fraction(4,3)*prod(Fraction(32+6*i,31+6*i) for i in range(Y-2))
    lower=Fraction(2**(Y+1),5**X)*Fraction(5**3,5**3+1)
    assert U<lower
    survivors=[o['s'] for o in outcomes if o['result']['kind']=='local_prime_chain']
    assert survivors==[11]
    return dict(status='CHARGED_HALF_FINITE_CERTIFICATES_GENERATED',Wmax=Wmax,K=K,s_cap=cap,periods=rows,
                period_residues=sum(r[2] for r in rows),totals=totals,candidates=outcomes,
                survivor_control=dict(a=22,X=X,Y=Y,binary_forest=data,
                                      upper_five=str(U),lower_five_e_ge_3=str(lower),closed=True))

if __name__=='__main__': print(json.dumps(generate(),sort_keys=True,indent=2))
