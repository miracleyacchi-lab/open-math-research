"""Independent exact checks: sieve/BFS source rows, run and dyadic sum lemmas."""
import json
from fractions import Fraction
from itertools import combinations_with_replacement
from math import isqrt,prod
from collections import deque


def prime_list(limit):
    v=bytearray(b'\1')*(limit+1);v[:2]=b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if v[p]:v[p*p::p]=b'\0'*((limit-p*p)//p+1)
    return [p for p in range(2,limit+1) if v[p]]

PR=prime_list(2**18+1)

def fac(n):
    result=[]
    for p in PR:
        if p*p>n:break
        while n%p==0:result.append(p);n//=p
    if n>1:result.append(n)
    return result

def independent_row(n,m):
    Q=(2**n+1)//(2**m+1) if m else 2**n+1
    f=fac(Q);w=f.count(5);roots=[p for p in f if p!=5]
    if 2 in roots or len(set(roots))!=len(roots):return 'duplicate_or_square'
    v=set();todo=deque(roots);h=0
    while todo:
        p=todo.popleft()
        if p in v:return 'duplicate_or_square'
        v.add(p);f=fac(p+1);h+=f.count(2);w+=f.count(5);children=[r for r in f if r not in (2,5)]
        if len(set(children))!=len(children):return 'duplicate_or_square'
        todo.extend(children)
    R=Fraction(prod(p+1 for p in v),prod(v))
    assert Q*R==2**h*5**w
    if R>=2:return 'ratio_ge_2'
    K=len(v)
    assert K<=h<=n+1 and w<=n+1
    for j in range(K+1):
        ps=sorted(v)[:j];f=Fraction(prod(p+1 for p in ps),prod(ps));remaining=v-set(ps)
        assert f.denominator==prod(p for p in ps if all((r+1)%p for r in ps))
        V=R*(1+Fraction(1,2**n));t=V/f-1
        assert t>0
        assert t<=Fraction(2,2**n)+2*sum((Fraction(1,p) for p in remaining),Fraction(0))
        if m and w:
            T=V/(1+Fraction(1,2**m))
            assert T!=f
            assert abs(T/f-1)<=Fraction(2,2**m)+2*sum((Fraction(1,p) for p in remaining),Fraction(0))
    return {'vertices':K,'W':w,'stages':K+1,'n':n,'M':m}


def runs(x):return (x & ~(x<<1)).bit_count()


def main():
    data=json.load(open('verification.json'));rows=[]
    for b in (1,2,4,8,16,32):
        rows.append(independent_row(b,None))
        for q in (3,5,7,11,13,17,19,23,29,31):
            j=1
            while b*q**j<=36:
                rows.append(independent_row(b*q**j,b*q**(j-1)));j+=1
    assert rows==data['actual_source_rows']
    changes=0
    for x in range(4096):
        for h in range(13):
            assert runs(x+2**h)<=runs(x)+1;changes+=1
            if x>=2**h:assert runs(x-2**h)<=runs(x)+1;changes+=1
    sums=0;L=2**10
    for K in range(1,8):
        for r in combinations_with_replacement(range(1,11),K):
            v=sum(L>>h for h in r)
            if v<L:assert v<=L-(L>>K)
            sums+=1
    envelope=0
    for K in range(1,65):
        delta=Fraction(1,2**K)
        for s in range(0,8):
            y=delta/Fraction(16*(K+2)*2**s)
            S=(1-delta)*y/(1-y)+K*y*y
            # F-1 <= S/(1-S); target for all q>=3 >= (1+y)/(1+y^3)-1
            assert 0<=S<1 and S/(1-S)<(1-delta/2)*y
            assert (1-delta/2)*y<(1+y)/(1+y**3)-1
            envelope+=1
    block=0
    for M in range(1,17):
        for q in range(3,64,2):
            Q=sum((-1)**i*2**(M*i) for i in range(q))
            assert Q*(2**M+1)==2**(M*q)+1
            assert runs(Q)==(q-1)//2+int(M>1);block+=1
    print(json.dumps({'status':'INDEPENDENT_VERTEX_CAP_ARITHMETIC_ACCEPTED','source_rows':len(rows),'source_prefixes':sum(r['stages'] for r in rows if isinstance(r,dict)),'binary_run_transitions':changes,'dyadic_sum_controls':sums,'pure_envelope_controls':envelope,'q_block_checks':block},indent=2,sort_keys=True))
if __name__=='__main__':main()
