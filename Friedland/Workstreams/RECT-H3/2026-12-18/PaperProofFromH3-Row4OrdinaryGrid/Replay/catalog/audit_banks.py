#!/usr/bin/env python3
"""Trim the pinned ordinary receipt into genuinely single-nested bank data."""
import collections,json,sys
from pathlib import Path
D=json.loads(Path(sys.argv[1] if len(sys.argv)>1 else 'PairedOrdinary186.json').read_text())
a,b,r=D['a'],D['b'],D['rank']
M=D['owner_counts']; A=[sum(M[:z]) for z in range(a)]
owner={A[g]+j:g for g,n in enumerate(M) for j in range(n)}
def make(g,s,n):
    u,v,o,j = [],[],[],[]
    order = [[],[],[],[]]
    z=n['owner']; p=(z+1)%a; m,succ,t=M[z],M[p],M[g]
    d=succ+m-b; w=D['data'][z][0]
    h=n['eval']-A[z]-w
    assert n['combination']['dimension']==d-h
    slot=0
    def actual(k):
        nonlocal slot
        g0=owner[k]
        if g0==z: order[0].append(slot);u.append(k-A[z])
        elif g0==p: order[3].append(slot);j.append(k-A[p])
        else:order[2].append(slot);o.append(k)
        slot+=1
    for k in s['completion']: actual(k)
    for x in s['tickets']:
        actual(x['eval'])
        for k in x['pure']: actual(k)
        if x is n:
            for k in range(h,d):
                order[1].append(slot);v.append(k);slot+=1
    perm=sum(order,[])
    assert sorted(perm)==list(range(b-t))
    assert all(len(set(l))==len(l) for l in [u,v,o,j])
    assert d<=w<=m and all(w<=k<m for k in u) and all(0<=k<d for k in v)
    assert all(0<=k<succ for k in j)
    physical=[*range(A[z],A[z]+m),*range(A[p],A[p]+succ),*range(A[g],A[g]+t),*o]
    assert len(physical)==len(set(physical)) and all(0<=k<r for k in physical)
    return dict(g=g,m=m,s=succ,t=t,d=d,w=w,starts=[A[z],A[p],A[g]],u=u,v=v,o=o,i=j,order=perm)
rows=[]
counts=collections.Counter()
for z in D['receivers']:
    for j,s in enumerate(z['slots']):
        n=[x for x in s['tickets'] if x['combination'] is not None]
        counts[len(n)]+=1
        if len(n)==1: rows.append(dict(slot=j,**make(z['g'],s,n[0])))
print('seats by nested count',dict(counts))
print('shapes',collections.Counter((x['m'],x['s'],x['t'],x['d'],x['w'],bool(x['i'])) for x in rows))
assert len(rows)==counts[1] and not any(k>=2 for k in counts)
Y=next(x for x in rows if x['d']==16 and x['i'] and x['s']==44)
print('checked smoke-test seat',Y)
Path('OrdinaryBankLedger186.json').write_text(json.dumps(rows,sort_keys=True,separators=(',',':'))+'\n')
Path('OrdinaryBankSample186.json').write_text(json.dumps(Y,sort_keys=True,separators=(',',':'))+'\n')
