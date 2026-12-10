#!/usr/bin/env python3
"""Exact finite certificates; no probabilistic primality test in verification."""
from pathlib import Path
from math import gcd, prod, isqrt
from functools import lru_cache
from collections import Counter
import base64, hashlib, json, zlib

HERE=Path(__file__).resolve().parent
raw=zlib.decompress(base64.b64decode((HERE/'certificate.b64').read_text().strip(),validate=True))
data=json.loads(raw)
C=Counter()
def v2(n):
    assert n>0
    return (n&-n).bit_length()-1

def odd(n):return n>>v2(n)

@lru_cache(None)
def prime_certificate(p):
    if p<=1000:
        assert p>=2 and all(p%i for i in range(2,isqrt(p)+1)),p
        return
    row=data['prime_certificates'][str(p)]
    fs=row['factors'];a=row['a']
    assert len({q for q,e in fs})==len(fs)
    assert all(2<=q<p and e>=1 for q,e in fs)
    assert prod(q**e for q,e in fs)==p-1
    for q,e in fs:prime_certificate(q)
    assert 1<a<p and pow(a,p-1,p)==1
    assert all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in fs)
    # Any prime divisor of p has an element of order p-1: Lucas criterion.
    C['lucas_certificates']+=1

def det_bareiss(M):
    A=[r[:] for r in M];n=len(A);s=1;old=1
    for k in range(n-1):
        i=next((i for i in range(k,n) if A[i][k]),None)
        if i is None:return 0
        if i!=k:A[i],A[k]=A[k],A[i];s=-s
        pivot=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                z=A[i][j]*pivot-A[i][k]*A[k][j]
                assert z%old==0
                A[i][j]=z//old
            A[i][k]=0
        old=pivot
    return s*A[-1][-1]

def resultant(f,g):
    # Descending coefficient order. R_t is monic.
    m,n=len(f)-1,len(g)-1
    M=[[0]*i+f+[0]*(n-i-1) for i in range(n)]
    M += [[0]*i+g+[0]*(m-i-1) for i in range(m)]
    return det_bareiss(M)

def R(t):return [(-1)**i for i in range(t)]

def check_certificates():
    expected={(q,t) for q in (11,13,17,19) for t in range(3,q,2) if 2*t>q and q-t>2}
    assert {(v['q'],v['t']) for v in data['cases']}==expected
    assert len(data['cases'])==len(expected)
    thresholds={}
    for v in data['cases']:
        q,t,ell=v['q'],v['t'],v['ell'];n=q-t-1
        prime_certificate(q);prime_certificate(ell)
        assert q%2==t%2==1 and q>t>q/2 and gcd(q,t)==1
        assert len({pow(2,j,ell) for j in range(ell-1)})==ell-1
        o=odd(ell-1)
        while o%q==0:o//=q
        assert (q-1)%o!=0
        assert [r['j'] for r in v['rows']]==list(range(1,ell-1))
        maxv=0
        for r in v['rows']:
            j=r['j'];z=abs(resultant(R(t),R(n)+[-2**j]))
            assert z==r['res'] and 0<z<=(n+2**j)**(t-1)
            f=r['factors']
            assert len({p for p,e in f})==len(f) and all(e>=1 for p,e in f)
            assert prod(p**e for p,e in f)==z
            for p,e in f:
                prime_certificate(p)
                if p!=2:maxv=max(maxv,v2(p-1))
                C['resultant_factor_entries']+=1
            C['resultants']+=1
        assert maxv==v['max_v2']
        b=max(2**maxv,2**((ell-1).bit_length()))
        assert b>=ell and b>=2**maxv
        thresholds[f'{q},{t}']=b
    assert C['lucas_certificates']==len(data['prime_certificates'])
    # Gap two: old-order argument, with the same small witness primes.
    for q,ell in ((5,13),(7,11),(11,13),(13,11),(17,11),(19,11)):
        prime_certificate(q);prime_certificate(ell)
        assert len({pow(2,j,ell) for j in range(ell-1)})==ell-1
        o=odd(ell-1)
        while o%q==0:o//=q
        assert (q-1)%o!=0
        thresholds[f'{q},{q-2}']=2**((ell-1).bit_length())
    C['gap_two_witnesses']=6
    return thresholds

def check_odd_sources():
    for beta in (3,5,7,11,13,17,19,31):
        for m in range(1,21):
            A=beta**m+1
            for k in range(0,7*m+1):
                r,s=divmod(k,m);x=beta**m;y=beta**s
                T0=beta**k//A+1
                S=sum((-1)**i*x**(r-1-i) for i in range(r))
                assert T0==y*S+(r%2==0)
                lam=v2(beta**gcd(m,k)-1)
                assert (T0-1)%2**lam==0
                C['ceiling_identities']+=1
                for H in range(1,13):
                    step=2**H
                    T=step*((T0+step-1)//step)
                    if v2(T)!=H:T+=step
                    assert v2(T)==H
                    d=A*T-beta**k
                    assert d>(2**min(H,lam)-1)*A
                    if beta==5:assert d>(A if H==1 else 3*A)
                    C['completed_odd_core_profiles']+=1
    # Base-free dyadic valuation inequality (synthetic congruence controls).
    for beta in (3,5,7,11,13,17,19):
        for N in range(1,30):
            v=v2(beta**N+1)
            for k in range(1,N+1):
                for H in range(1,8):
                    M=2**(v+H)
                    Q=M*((beta**k)//M+1)
                    if v2(Q)!=v+H:Q+=M
                    d=Q-beta**k
                    assert d>=2**min(v+H,v2(beta**k-1))-1
                    C['base_free_odd_charge_profiles']+=1

def main():
    thresholds=check_certificates()
    check_odd_sources()
    print(json.dumps({'certificate_sha256':hashlib.sha256(raw).hexdigest(),'threshold_b':thresholds,'counts':dict(C)},sort_keys=True,separators=(',',':')))
if __name__=='__main__':main()
