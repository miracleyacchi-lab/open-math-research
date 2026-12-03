"""Exact regression and finite modular certificates for the forced-parent theorem.
The universal statement is established in README.md, not by these tests.
Python 3.10+, standard library only.
"""
from fractions import Fraction as F
from math import isqrt, prod, gcd
from itertools import combinations, product
import json

def prime(n):
    return n >= 2 and (n == 2 or (n%2 and all(n%d for d in range(3,isqrt(n)+1,2))))

def divisors(n): return [d for d in range(1,n+1) if n%d==0]
def factors(n):
    f={}
    d=2
    while d*d<=n:
        while n%d==0:f[d]=f.get(d,0)+1;n//=d
        d+=1
    if n>1:f[n]=1
    return f

def mu(n):
    f=factors(n)
    return 0 if any(e>1 for e in f.values()) else (-1)**len(f)

def phi(n):
    v=n
    for p in factors(n):v=v//p*(p-1)
    return v

def packet(b,d):
    z=F(1)
    for r in divisors(d):
        z*=F(2**(b*r)+1)**mu(d//r)
    assert z.denominator==1
    return z.numerator

def envelopes(M):
    x=2**M;y=F(1,x);S=y**3/(1-y*y)
    A=(1+y)*(1-S);B=(1+y)/(1-S)
    U=1/((1-5*y/8)*(1-y/3))
    assert 1<A<B<1+2*y
    assert A>U
    assert (1+y)/(1-S)<F(4,3)
    assert (5*F(1,64**4)+F(1,64**2)+F(19,64))<1
    # Verify exact polynomial factorization, not a numerical logarithm.
    assert (A*(1-5*y/8)*(1-y/3)-1)*(1-y*y)==-y*(y+1)*(5*y**4-18*y**3+y*y+19*y-1)/24
    return A,B,U


def log5(x,K):
    assert x%4==1
    t=0
    for i in range(K-2):
        m=1<<(i+3)
        if pow(5,t,m)!=x%m:t+=1<<i
    assert pow(5,t,1<<K)==x%(1<<K)
    return t

def residues(K):
    # Exact trial division is feasible for all prime exponent candidates below 34.
    H=[h for h in range(3,K,2) if prime(h) and prime(2**h-1)]
    m=1<<K;rows=[]
    for k in range(len(H)+1):
        for hs in combinations(H,k):
            v=prod(1-(1<<h) for h in hs)%m
            t=log5(-pow(3*v,-1,m)%m,K)
            assert t%2==1
            rows.append({'t':t,'exponents':list(hs)})
    rows.sort(key=lambda r:r['t'])
    assert len({r['t'] for r in rows})==2**len(H)
    return {'K':K,'period':1<<(K-2),'eligible_exponents':H,'minimum':rows[0]['t'],'min_excluding_7_and_31':min(r['t'] for r in rows if not {3,5}&set(r['exponents'])),'min_excluding_7_31_127':min(r['t'] for r in rows if not {3,5,7}&set(r['exponents'])),'rows':rows}

def main():
    count=0
    for M in range(6,401,2):envelopes(M);count+=1
    packets=0;negative=0;positive=0
    for b in (8,16,32):
        for d in range(1,82,2):
            rad=prod(factors(d));c=d//rad;M=b*c;x=2**M;y=F(1,x);S=y**3/(1-y*y)
            R=F(packet(b,d),2**(b*phi(d)))
            eps=mu(rad)
            assert (1+y)**eps*(1-S)<=R<=(1+y)**eps/(1-S)
            if eps<0:
                A,B,U=envelopes(M)
                assert F(1,2)<R<1 and A<=1/R<=B and 1/R>U
                negative+=1
            else:
                assert 1<R<F(4,3)
                positive+=1
            packets+=1
    modular=0
    # q=3, q=5, or q coprime to 15; all possible residue/parity choices.
    for k in range(4,8):
        for q in (3,5,7,11,13,17,19,23,29,31):
            force_even=(k%2==1 and q==3) or (k%2==0 and q==5)
            for r in range(12):
                if r%2!=int(force_even):continue
                Mmod=(pow(2,k,30)*pow(q,r,30))%30
                assert Mmod%3==2 or Mmod%5 in (1,4)
                modular+=1
    # For k>=3, a non-power-of-two k implies a factor of 2^k+1.
    # If k is a power of two >=4, parent 2^(2^k+2)-3 is divisible by 11.
    base_cases=0
    for k in range(3,101):
        if k&(k-1):
            odd=k
            while odd%2==0:odd//=2
            assert odd>=3 and (2**k+1)%(2**(k//odd)+1)==0
        else:
            assert k%4==0 and pow(2,(pow(2,k,10)+2)%10,11)==3
        base_cases+=1
    # Abstract packet grouping: verify the exact combinatorial count of groups
    # that could contain a zero-charge negative packet, including repeated exponents.
    group_controls=0
    for w in range(1,6):
        for ms in product(range(1,5),repeat=w):
            groups=set();sz=0
            for js in product(*(range(m+1) for m in ms)):
                c=tuple(max(0,j-1) for j in js);sz+=1
                if any(c) and sum(j>0 for j in js)%2:groups.add(c)
            assert sz==prod(m+1 for m in ms)
            assert len(groups)==prod(ms)-1-(prod(m-1 for m in ms) if w%2==0 else 0)
            cap=sz-len(groups)
            if w%2==0 or 1 in ms:assert sz<=2*cap
            group_controls+=1
    out={'status':'FORCED_PARENT_AND_DYADIC_CERTIFICATES_ACCEPTED','envelope_tests':count,'cyclotomic_checks':packets,'negative_packets':negative,'positive_packets':positive,'modular_cases':modular,'base_cases':base_cases,'group_controls':group_controls,'beta_residues':[residues(K) for K in (21,25,34)],'scope':'Exact finite regression and complete residue classes, not a proof of unconditional H2.'}
    assert [x['minimum'] for x in out['beta_residues']]==[7485,40253,25788341]
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
