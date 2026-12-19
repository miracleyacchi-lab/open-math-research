"""Replay the ANCHOR_SPLIT group choices of the existing Hall pilot.
Only literal transport counts, donor-group labels, and balanced slot loads;
does not certify the split-ladder jet geometry.
"""
from collections import Counter
from itertools import accumulate
import json
from pathlib import Path

def labels(d,p):
    # Physical anchor counts followed by the remaining pure core + tail tokens.
    if d==1 and p==2:return [2]
    if d==1 and p==3:return [1,2]
    if d==1 and p==4:return [1,3]
    if d==2 and p==3:return [2,4]
    if d==2 and p==4:return [1,2,5]
    if d==2 and p==5:return [1,2,3,4]
    if d==2 and p==6:return [1,3,3,5]
    raise ValueError((d,p))

def choose(d,p,x):
    token=labels(d,p)
    for m in range(1<<len(token)):
        if sum(z for i,z in enumerate(token) if m>>i&1)==x:
            return 'tokens',m
    # ANCHOR_SPLIT §2, exceptional four-label class-two split.
    if (d,p,x)==(2,4,4):return 'two_pair_limit',0
    if p==2*d+2 and x in (2,d*p-2):return 'two_plain_cores',0
    raise ValueError((d,p,x))

def splitgroups(M,d,margin):
    n=(M-2)//(d+1); assert n>=2
    q,s=divmod(M,n)
    lens=[q]*(n-s)+[q+1]*s
    assert sum(lens)==M and min(lens)>=d+1 and d+2<=lens[-2]<=lens[-1]<=2*d+2

    def partitions(m,lo):
        if m==0:
            yield []
        for p in range(lo,min(2*d+2,m)+1):
            for tail in partitions(m-p,p):
                yield [p]+tail

    def rec(i,need,acc,lens):
        n=len(lens)
        if i==n:
            if not any(need): yield acc
            return
        p=lens[i]; size=d*p
        for j in range(3):
            if need[j]>=size:
                q=list(need); q[j]-=size
                yield from rec(i+1,tuple(q),acc+[dict(length=p,targets=[j],shares=[size],mode='whole',mask=0)],lens)
        if p<d+2:return
        for j in range(3):
            for k in range(j+1,3):
                for x in range(max(1,size-need[k]), min(size-1,need[j])+1):
                    try: mode,mask=choose(d,p,x)
                    except ValueError:continue
                    q=list(need); q[j]-=x; q[k]-=size-x
                    yield from rec(i+1,tuple(q),acc+[dict(length=p,targets=[j,k],shares=[x,size-x],mode=mode,mask=mask)],lens)
    best=None
    score=lambda out:sum(G['mode'] not in ('tokens','whole') for G in out)
    for sizes in [lens,*partitions(M,d+1)]:
        for out in rec(0,tuple(margin),[],sizes):
            if best is None or score(out)<score(best):best=out
            if score(best)==0:return best
    assert best is not None
    return best

def example():
    a=b=25;c=55;L=a+b-2;r=(a*b*c+L+c-1)//(L+c)
    M=[(i+1)*r//a-i*r//a for i in range(a)]
    K=[b-m for m in M]
    d=[M[i]+M[(i+1)%a]-b for i in range(a)]
    e=[c-M[g]-M[g-1] for g in range(a)]
    N=[r-M[g]-M[g-1] for g in range(a)]
    X=[K[g]*e[g]-N[g] for g in range(a)]
    supply=[x*y for x,y in zip(M,d)]; total=sum(supply)
    slack=total-sum(max(x,0) for x in X)
    Z=[max(x,0)+(g+1)*slack//a-g*slack//a for g,x in enumerate(X)]
    assert sum(Z)==total
    s=list(accumulate(supply,initial=0)); t=list(accumulate([Z[(g+2)%a] for g in range(a)],initial=0))
    def lift(P,i):
        q,k=divmod(i,a);return P[k]+q*total
    k=max(s[i]-lift(t,i+2) for i in range(a)); assert k==-30
    margins=[[max(0,min(s[i+1],lift(t,i+j+1)+k)-max(s[i],lift(t,i+j)+k)) for j in range(3)] for i in range(a)]
    assert list(map(sum,margins))==supply
    assert [sum(margins[(g-2-j)%a][j] for j in range(3)) for g in range(a)]==Z
    donors=[splitgroups(M[i],d[i],margins[i]) for i in range(a)]
    byreceiver=[[] for _ in range(a)]
    for i,ds in enumerate(donors):
        assert sum(x['length'] for x in ds)==M[i]
        sums=[0,0,0]
        for G in ds:
            for j,x in zip(G['targets'],G['shares']):
                sums[j]+=x
                if x:byreceiver[(i+2+j)%a].append((i,G['length'],x))
        assert sums==margins[i]
    slackrows=[]
    for g,groups in enumerate(byreceiver):
        P=sum(p for i,p,x in groups)
        mx=max((d[i] for i,p,x in groups),default=0)
        z=sum(x for i,p,x in groups); assert z==Z[g]
        delta=z-X[g]
        assert delta>=0 and all(p<=e[g] and M[(i+1)%a]>=K[g] for i,p,x in groups)
        slackrows.append(N[g]-P-delta-(e[g]-1)*mx)
    assert min(slackrows)>=0
    stats={'a':a,'b':b,'c':c,'rank':r,'group_count':sum(map(len,donors)),
           'exceptional_two_pair_limits':sum(G['mode']=='two_pair_limit' for ds in donors for G in ds),
           'min_slot_slack':min(slackrows),'max_group_len':max(G['length'] for ds in donors for G in ds),
           'lengths':{str(k):v for k,v in sorted(Counter((d[i],G['length']) for i,ds in enumerate(donors) for G in ds).items())}}
    return {'stats':stats,'margins':margins,'donors':donors,'slot_slack':slackrows}

if __name__=='__main__':
    a=example()
    Path(__file__).with_name('hall-anchor-pilot.json').write_text(json.dumps(a,sort_keys=True,separators=(',',':'))+'\n')
    print(json.dumps(a['stats'],sort_keys=True))
