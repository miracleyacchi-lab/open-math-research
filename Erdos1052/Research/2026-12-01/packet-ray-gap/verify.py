#!/usr/bin/env python3
"""Independent certificate verifier. Does not import generator code.
Checks each finite tree exhaustively, with independent prime sieve + trial division,
exact inequalities and every smooth exponent pair up to the certified boundary.
"""
from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
from pathlib import Path
import json, sys

BASE={1:(3,),2:(7,13),4:(79,157,313)}

def setup(maxn):
    cap=isqrt(maxn)+1
    sieve=bytearray(b'\1')*(cap+1);sieve[:2]=b'\0\0'
    for i in range(2,isqrt(cap)+1):
        if sieve[i]:sieve[i*i::i]=b'\0'*((cap-i*i)//i+1)
    return tuple(i for i in range(2,cap+1) if sieve[i])

@lru_cache(None)
def isprime(n):
    if n<2:return False
    assert n<=MAX_VERIFIED
    for p in PRIMES:
        if p*p>n:return True
        if n%p==0:return False
    return True

def pairs(limit):
    # independent exponent rectangle + exact product cut
    return {2**h*5**t for h in range(1,limit.bit_length())
            for t in range(limit.bit_length()) if 2**h*5**t<=limit}

def normalized(n,b):
    # use exponential/binary search for the denominator, distinct from generator
    lo,hi=0,n.bit_length()
    while hi-lo>1:
        m=(lo+hi)//2
        if b**m<=n:lo=m
        else:hi=m
    return F(n,b**lo)

def verify_row(row,residual):
    if residual:
        b,h=row['b'],row['h']; B=5**b; base=BASE[b];T=normalized((B+1)*2**h,5)
        Tmax=2/prod((F(p+1,p) for p in base),start=F(1));grid=5
        k=row['q_min']; x=B**k
        def allowed(p):return p>2 and p!=5 and p not in base and (b!=1 or p%3==1) and isprime(p)
    else:
        src,w=row['source'],row['w'];p,b=(5,2) if src=='binary' else (2,5)
        T=normalized(p**w,b);Tmax=F(3,2) if src=='binary' else F(2); B=4 if src=='binary' else 5;grid=b
        k=row['qpower_min']; x=B**k
        def allowed(p):return p>2 and p!=5 and (src=='five' or p%3==1) and isprime(p)
        assert F(x-1,x)>=T/grid and grid*F(x-1,x)>=Tmax
        assert x>=row['x_min']
    assert T==F(row['target']) and 1<T<grid and T!=Tmax
    if row['type']=='above_total':
        assert T>Tmax
        if residual: assert T*F(x,x+1)>=Tmax
        else: assert T*F(x-1,x)>=Tmax
        return 0
    assert row['type']=='gap' and T<Tmax
    gamma=F(row['gap']); assert gamma>0
    if residual: assert T/x<=gamma
    else:assert T/(x-1)<=gamma
    cap=row['leaf_cap']; assert (cap-1)*(T-1)<=2<cap*(T-1)
    assert gamma<=T-1 and gamma<=T-F(cap+2,cap)
    starts={(m-1,) for m in pairs(cap+1) if allowed(m-1)}
    assert len(starts)==row['leaf_count']
    nodes={tuple(n['path']):n for n in row['nodes']};assert len(nodes)==len(row['nodes'])
    visited=set();todo=list(starts)
    while todo:
        path=todo.pop();assert path not in visited;visited.add(path)
        n=nodes[path];p=path[-1];assert allowed(p)
        f=prod((F(q+1,q) for q in path),start=F(1));upper=f*F(p,p-1)
        assert f==F(n['F']) and upper==F(n['upper']) and f!=T
        if n['status']=='above':
            assert f>T and (residual or gamma<=f-T)
        elif n['status']=='below':
            assert upper<T and gamma<=T-upper
        else:
            assert n['status']=='branch' and f<T<=upper and gamma<=T-f
            c=n['cap'];assert (c-1)*(T-f)<=2*f<c*(T-f)
            assert gamma<=T-f*F(c+2,c)
            children={m*p-1 for m in pairs((c+1)//p) if allowed(m*p-1)}
            assert children==set(n['children']) and all(p<q<=c for q in children)
            todo.extend(path+(q,) for q in children)
    assert visited==set(nodes)
    return len(visited)

def main():
    global PRIMES,MAX_VERIFIED
    pair=json.load(open(sys.argv[1])); res=json.load(open(sys.argv[2]))
    rows=pair['rows']+res['rows']; assert all(r['type']!='incomplete' for r in rows)
    maxn=max([r.get('leaf_cap',0) for r in rows]+[n.get('cap',0) for r in rows for n in r.get('nodes',[])]+[n['path'][-1] for r in rows for n in r.get('nodes',[])])
    PRIMES=setup(maxn); MAX_VERIFIED=maxn
    W=pair['max_w'];H=res['max_h'];assert {(r['source'],r['w']) for r in pair['rows']}=={('binary',i) for i in range(1,W+1)}|{('five',i) for i in range(2,W+1)}
    assert {(r['b'],r['h']) for r in res['rows']}=={(b,h) for b in BASE for h in range(1,H+1)}
    assert len(pair['rows'])==2*W-1 and len(res['rows'])==3*H
    totals={}
    for name,rr,flag in [('paired',pair['rows'],False),('residual',res['rows'],True)]:
        totals[name]={'rows':len(rr),'nodes':sum(verify_row(r,flag) for r in rr)}
    # Recompute global thresholds and exact exponent consequences, not supplied by generators.
    thresholds={str(b):max(r['q_min'] for r in res['rows'] if r['b']==b) for b in BASE}
    lower=[]
    for b,pp in BASE.items():
        base=prod((F(p+1,p) for p in pp),start=F(1));assert thresholds[str(b)] <= (41+b-1)//b
        z=2**(H+1)*(5**b+1)*base/2
        e=1
        while 5**e+1<=z:e+=1
        q=max(3,(e+b-1)//b)
        while q%2==0 or not isprime(q):q+=1
        h0=sum(((p+1)&-(p+1)).bit_length()-1 for p in pp)
        lower.append(dict(b=b,h_res_min=H+1,a_min=H+1+h0,e_min_without_q_prime=e,e_min_with_q_prime=b*q))
    summary=dict(status='INDEPENDENT_COMPLETE_TREE_CERTIFICATES_ACCEPTED',totals=totals,paired_thresholds={src:max(r['qpower_min'] for r in pair['rows'] if r['source']==src) for src in ('binary','five')},residual_thresholds=thresholds,lower=lower,max_verified_integer=maxn)
    print(json.dumps(summary,sort_keys=True,indent=2))
if __name__=='__main__':main()
