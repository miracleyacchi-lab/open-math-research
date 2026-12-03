"""Independent BFS and complete prime-sieve verification of CLOSED gap rows."""
from math import isqrt,prod
from fractions import Fraction as F
from collections import defaultdict,deque
from bisect import bisect_right
from functools import lru_cache
import json

rows=json.load(open('gaps.json'))
cap=max(row['max_bound'] for row in rows if row['status']=='CLOSED')
sieve=bytearray(b'\x01')*(cap+1);sieve[0:2]=b'\x00\x00'
for p in range(2,isqrt(cap)+1):
    if sieve[p]:sieve[p*p:cap+1:p]=b'\x00'*((cap-p*p)//p+1)
index=defaultdict(list)
for q in range(3,cap+1,2):
    if q==5 or not sieve[q]:continue
    d=q+1
    for r in (2,5):
        while d%r==0:d//=r
    index[d].append(q)

@lru_cache(None)
def factor_set(n):
    assert n>0
    out=set();p=2
    while p*p<=n:
        if n%p==0:
            out.add(p)
            while n%p==0:n//=p
        p+=1 if p==2 else 2
    if n>1:out.add(n)
    return frozenset(out)

def hi_of(L,g):
    k=1;H=2
    while 2*L*(10*(k+1)**2+16*(k+1)+24)>=g*H:
        k+=1;H*=2
    return H

def run(row):
    L=F(row['L']);s=row['s'];todo=deque([(1,(),F(1),False,1,frozenset())]);nodes=edges=multi=sw=leaf=0;gmin=L-1;mb=0;mq=1
    while todo:
        p,roots,f,was_unary,prior,S=todo.popleft();nodes+=1;mq=max(mq,p);g=L-f;gmin=min(gmin,g);hi=hi_of(L,g);mb=max(mb,hi);assert hi<=cap
        R=prod(roots);N=f*R;assert N.denominator==1;r=2*R-int(N)
        divisors=[1]
        for z in roots:divisors += [z*d for d in divisors]
        for d in divisors:
            li=index.get(d,[])
            for q in li[bisect_right(li,p):bisect_right(li,hi)]:
                f2=f*F(q+1,q)
                if f2>=L:continue
                RR=tuple(sorted([z for z in roots if d%z!=0]+[q]));R2=prod(RR);N2=f2*R2;assert N2.denominator==1
                rr=2*R2-int(N2);assert rr>0
                unary=d in roots
                switch=was_unary and unary and d!=p
                marks=[r,rr] if d==1 else [prior,r,rr] if switch else []
                SS=set(S);allowed=True
                for x in marks:
                    for z in SS:
                        while x%z==0:x//=z
                    if x>1 and len(SS)>=s:allowed=False;break
                    SS|=factor_set(x)
                    if len(SS)>s:allowed=False;break
                if not allowed:continue
                todo.append((q,RR,f2,unary,r,frozenset(SS)));edges+=1;multi+=len(RR)>=2;sw+=switch;leaf+=d==1
    return dict(nodes=nodes,edges=edges,max_label=mq,max_bound=mb,multiroot_states=multi,switches=sw,leaf_marks=leaf,delta=str(gmin/2))

if __name__=='__main__':
    out=[]
    for row in rows:
        if row['status']!='CLOSED':continue
        res=run(row)
        assert all(row[k]==v for k,v in res.items()),(row,res)
        out.append(dict(L=row['L'],s=row['s'],**res))
    print(json.dumps(dict(sieve_cap=cap,ordinary_part_index=len(index),closed_rows=len(out),open_rows=len(rows)-len(out),verified=out,status='ALL_CLOSED_GAPS_MATCH'),sort_keys=True,indent=2))
