#!/usr/bin/env python3
"""Independent coefficient DP and forward residue-set verifier (stdlib only)."""
from functools import lru_cache
from fractions import Fraction as F
from math import isqrt,comb
import json,sys

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def v2(n):
    n=abs(n);assert n
    v=0
    while n%2==0:n//=2;v+=1
    return v

def qres(b,q,k):
    # Independent reduction: divide out 2, then invert the remaining odd denominator.
    B=5**b;M=1<<k
    num=(pow(B,q,2*M)+1)%(2*M)
    assert num%2==0
    return (num//2)*pow((B+1)//2,-1,M)%M

@lru_cache(None)
def residues(k,w,suffix):
    M=1<<k; out={M-1}
    for h in range(1,k):
        m=1<<(k-h)
        for t in range(w+1):
            mult=(1<<h)*5**t
            if (h+t)&1:
                out.update((mult*p-1)%M for p in residues(k-h,w-t,suffix))
            elif suffix:
                out.add((mult*(m-1)-1)%M)
    return frozenset(out)

def main(path):
    data=json.load(open(path)); rows=data['dp']
    K=max(r['k'] for r in rows);W=max(r['w'] for r in rows)
    # Coefficients of 1/(1-G), built by appending a good block.
    good=[[0]*(W+1) for _ in range(K)];good[0][0]=1
    for n in range(K):
        for t in range(W+1):
            c=good[n][t]
            if c:
                for h in range(1,K-n):
                    for u in range(W-t+1):
                        if (h+u)%2:good[n+h][t+u]+=c
    # Independent coefficients of E/(1-G): append exactly one bad last block.
    bad=[[0]*(W+1) for _ in range(K)]
    for n in range(K):
        for t in range(W+1):
            c=good[n][t]
            if c:
                for h in range(1,K-n):
                    for u in range(W-t+1):
                        if (h+u)%2==0:bad[n+h][t+u]+=c
    for r in rows:
        k,w,s=r['k'],r['w'],r['suffix']
        expected=sum(good[n][t]+(bad[n][t] if s else 0) for n in range(k) for t in range(w+1))
        assert expected==r['crossing_words']
        assert r['word_bound_capped_at_odd_exponents']==min(expected,2**(r['m']-1))
    allq=[n for n in range(3,65536,2) if prime(n)]
    total=0
    for r in data['finite']:
        m,b,k,w=r['m'],r['b'],r['k'],r['w']
        qmin=max((41+b-1)//b if r['scope']=='L5=2' else 5,k+3*w+4)
        qs=[q for q in allq if qmin<=q<2**m and (b!=1 or r['scope']!='L5=2' or q%6==1)]
        eligible=residues(k,w,b!=1)
        passed=[q for q in qs if qres(b,q,k) in eligible]
        assert len(qs)==r['q_count'] and qmin==r['q_min']
        assert len(passed)==r['passing'] and passed[:12]==r['first_passing']
        assert len({qres(b,q,k) for q in qs})==len(qs)
        total+=len(qs)
    # Direct big-integer check of the 2-adic difference identity and modular quotient.
    checks=0
    for b in (1,2,4):
        B=5**b
        vals={q:(B**q+1)//(B+1) for q in range(1,66,2)}
        for q,Q in vals.items():
            for k in range(1,22):
                assert qres(b,q,k)==Q%(1<<k);checks+=1
            for r,R in vals.items():
                if r<q:
                    assert v2(Q-R)==1+v2(b)+v2(q-r);checks+=1
    # Verify exact Fibonacci zero-cost identities from independent coefficients.
    f=[0,1]
    for _ in range(K+2):f.append(f[-1]+f[-2])
    for k in range(1,K+1):
        assert sum(good[n][0] for n in range(k))==f[k+1]
        assert sum(good[n][0]+bad[n][0] for n in range(k))==f[k+2]-1
    # Rational constants and exponent saving, no floating-point dependency.
    z,y=F(23,40),F(1,5)
    # Sum even/odd parity classes separately to verify generating functions.
    oddh=z/(1-z*z);evenh=z*z/(1-z*z);event=1/(1-y*y);oddt=y/(1-y*y)
    g=oddh*event+evenh*oddt; e=oddh*oddt+evenh*event
    assert str(g)==data['G'] and str(e)==data['E']
    assert str(1/(1-g))==data['S']['False'] and str((1+e)/(1-g))==data['S']['True']
    assert g<1 and (F(40,23)**12)*5<2**12
    print('INDEPENDENT_FIVE_SOURCE_DIGIT_LANGUAGE_ACCEPTED')
    print('coefficient_rows',len(rows),'finite_rows',len(data['finite']),'prime_residue_checks',total)
    print('valuation_and_modular_checks',checks,'fibonacci_identities',2*K)
    print('all exact arithmetic; primality of Q and full exact balance not tested')

if __name__=='__main__':main(sys.argv[1])
