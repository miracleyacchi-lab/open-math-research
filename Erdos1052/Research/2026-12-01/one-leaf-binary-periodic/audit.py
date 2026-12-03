#!/usr/bin/env python3
"""Exact certificates for one-leaf binary quotient bounds; no probable primes."""
import json, math, sys
BASES=(1,2,4,8,16)
MAX_W=8
SMALL=(3,5,7,11,13,17,19,23,29,31,37,41,43,47)

def sieve(n):
    a=bytearray(b'\1')*(n+1);a[:2]=b'\0\0'
    for p in range(2,math.isqrt(n)+1):
        if a[p]:a[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if a[p]]

def pattern(D,r):
    M=D*r;x=1;i=0;first=last=None;gap=0;count=0
    while True:
        R=(-x)%D
        if R%2 and (x+R)%M==0:
            if first is None:first=i
            else:gap=max(gap,i-last)
            last=i;count+=1
        x=2*x%M;i+=1
        if x==1:break
        assert i<M
    if not count:return None
    gap=max(gap,first+i-last)
    return dict(D=D,r=r,period=i,first_bad=first,last_bad=last,bad_count=count,max_gap=gap)

def best(D,T):
    tests=SMALL if T<=4 else (3,)
    options=[c for r in tests if (c:=pattern(D,r)) is not None]
    assert options
    return min(options,key=lambda c:(c['max_gap'],c['r'],c['period']))

def chain(B,q):
    E=B*q;C=2**B+1;Q,rem=divmod(2**E+1,C);assert rem==0
    p=Q;w=0
    while p%5==0:p//=5;w+=1
    T=w;H=0;S=0;rows=[]
    while p>1:
        assert p%2==1 and p%5!=0
        M=2**H*5**T
        assert M*p==Q+S and 0<=S<=M-5**w
        n=E-H;D=C*5**T
        if n>0:
            R=D*p-2**n
            assert 0<R<D and R%2==1 and R==(-pow(2,n,D))%D
        else:R=None
        z=p+1;h=(z&-z).bit_length()-1;z>>=h;t=0
        while z%5==0:z//=5;t+=1
        if n>0 and 2**n>2*D:
            assert R is not None
            assert h==((R+D)&-(R+D)).bit_length()-1
            assert n-h>0
            for j in range(1,h):assert ((-pow(2,n-j,D))%D)%2==0
        rows.append(dict(p=p,h=h,t=t))
        S+=M;H+=h;T+=t;p=z
    assert 2**H*5**T==Q+S
    return w,T,rows

def classify(B,q,W,primes):
    w,cost,rows=chain(B,q)
    if not rows:return dict(q=q,status='empty',cost=cost)
    if cost>W:return dict(q=q,status='over_budget',cost=cost)
    for row in rows:
        p=row['p']
        for r in primes:
            if r*r>p:break
            if p%r==0:return dict(q=q,status='composite',cost=cost,p=p,divisor=r)
    if all(math.isqrt(row['p'])<=primes[-1] for row in rows):
        return dict(q=q,status='prime_chain',cost=cost,chain=[r['p'] for r in rows])
    return dict(q=q,status='unresolved',cost=cost,chain=[r['p'] for r in rows])

def main():
    primes=sieve(100000);out=[]
    for B in BASES:
        C=2**B+1
        certs=[best(C*5**T,T) for T in range(MAX_W+1)]
        caps=[]
        for W in range(MAX_W+1):
            use=certs[:W+1]
            K=max((c['D']*max(2,c['r'])).bit_length() for c in use)
            cap=K+sum(c['max_gap']-1 for c in use)
            caps.append(dict(W=W,K=K,E_cap=cap,q_cap=cap//B))
        maxq=caps[-1]['q_cap'];cases=[classify(B,q,MAX_W,primes) for q in range(3,maxq+1,2)]
        out.append(dict(B=B,certificates=certs,caps=caps,cases=cases))
        print('completed B=',B,'q cap=',maxq,'cases=',len(cases),file=sys.stderr,flush=True)
    print(json.dumps(dict(status='EXACT_PERIODIC_BINARY_QUOTIENT_CERTIFICATES',bases=out,trial_limit=100000,max_W=MAX_W),indent=2,sort_keys=True))
if __name__=='__main__':main()
