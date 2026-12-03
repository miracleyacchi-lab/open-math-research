#!/usr/bin/env python3
"""Independent reverse graph enumeration and ascending subset DFS."""
import json
from fractions import Fraction
from math import gcd, prod, isqrt

def isprime(n):
    return n>=2 and not any(n%j==0 for j in range(2,isqrt(n)+1))
def v(n,p):
    t=0
    while n%p==0:n//=p;t+=1
    return t

def factor(n):
    factors=[]
    for p in range(2,isqrt(n)+1):
        while n%p==0:factors.append(p);n//=p
        if n==1:break
    if n>1:factors.append(n)
    return factors

def enumerate_forests():
    primes=[p for p in range(3,44,2) if p!=5 and isprime(p)]
    info={}
    for p in primes:
        f=factor(p+1);ch=[q for q in f if q not in (2,5)]
        if len(ch)==len(set(ch)):info[p]=(set(ch),prod(q for q in f if q in (2,5)))
    def dfs(i,ps,roots,records):
        if i==len(primes):
            yield ps,records
            return
        p=primes[i]
        yield from dfs(i+1,ps,roots,records)
        if p in info and info[p][0]<=roots:
            ch,m=info[p];nr=(roots-ch)|{p}
            # Recalculate numerator independently from all local multipliers.
            n=prod(info[q][1] for q in ps+[p])
            yield from dfs(i+1,ps+[p],nr,records+[(prod(nr),n,ch,m)])
    return dfs(0,[],set(),[(1,1,set(),1)])

def run():
    count=dict(forests=0,target_cases=0,prefixes=0,unary_steps=0,prunes=0,unpruned_steps=0,
               predecessor_states=0,predecessor_edges=0,cycles=0,affine_returns=0,block_checks=0)
    for ps,rec in enumerate_forests():
        count['forests']+=1
        L=sum(len(row[2])==0 for row in rec[1:]);S=0;runs=0;prev=None
        for p,row in zip(ps,rec[1:]):
            ch=row[2]
            if len(ch)==1:
                if prev not in ch:
                    runs+=1
                    if prev is not None:S+=1
                prev=p
            else:prev=None
        J=L+S
        assert runs+sum(len(x[2])!=1 for x in rec[1:])<=4*J
        if not ps:continue
        fs=[Fraction(prod(q+1 for q in ps[:i]),prod(ps[:i])) for i in range(len(ps)+1)]
        for T in map(Fraction,('2','5/4','25/16','125/64','50/26','250/126')):
            if fs[-1]>=T:continue
            count['target_cases']+=1;A=T.numerator;B=T.denominator
            for i,(R,N,ch,m) in enumerate(rec):
                f=fs[i];assert f==Fraction(N,R)
                count['prefixes']+=1
                if i==len(ps):break
                q=ps[i];r=A*R-B*N
                assert r>0
                if (q-1)*r>4*A*J*R:
                    assert 2*B*R*(fs[-1]-f)<r
                    count['prunes']+=1;break
                count['unpruned_steps']+=1
                assert q<=1+4*A*J*R
                if i:assert r*ps[i-1]<=4*A*J*R
                Rn,Nn,chn,mn=rec[i+1]
                if len(chn)==1:
                    Q=R//next(iter(chn))
                    assert A*Rn-B*Nn+A*Q==mn*r
                    count['unary_steps']+=1
                P=max(2,ps[i-1] if i else 1)
                assert R<=P**J and q<=1+4*A*J*P**J
                count['block_checks']+=1
    for c in range(1,81):
        D=4*c;a=v(c,2);b=v(c,5)
        for mixed in (False,True):
            pred={};ms={};st={r for r in range(1,D+1) if v(r,2)==a and (not mixed or v(r,5)==b)}
            count['predecessor_states']+=len(st)
            for s in st:
                j=v(s+c,2)-a;k=v(s+c,5)-b if mixed else 0
                if j<1 or k<0:continue
                m=2**j*5**k
                if (s+c)%m:continue
                r=(s+c)//m
                if r not in st:continue
                pred[s]=r;ms[s]=m
            count['predecessor_edges']+=len(pred)
            # Cycles are found by stripping sinks from the reverse map, then
            # stripping vertices of indegree zero (equivalently noncycles).
            live=set(st)
            while True:
                nxt={r for r in live if r in pred and pred[r] in live}
                if nxt==live:break
                live=nxt
            while True:
                nxt={pred[r] for r in live}
                if nxt==live:break
                live=nxt
            while live:
                start=min(live);cycle=[];cur=start
                while cur not in cycle:
                    cycle.append(cur);cur=pred[cur]
                assert cur==start
                live.difference_update(cycle)
                count['cycles']+=1
                # Compose the affine map in forward order using integers.
                C=1;E=0
                for s in reversed(cycle):
                    m=ms[s];C=m*C;E=m*E+1
                for p in (3,7,11,13,17,19,23,31):
                    assert gcd(C,p)==1
                    image=0
                    for k in range(p):
                        image=(C*image-E)%p
                        if image==0:break
                    else:raise AssertionError
                    count['affine_returns']+=1
    print(json.dumps(count,sort_keys=True,indent=2))
if __name__=='__main__':run()
