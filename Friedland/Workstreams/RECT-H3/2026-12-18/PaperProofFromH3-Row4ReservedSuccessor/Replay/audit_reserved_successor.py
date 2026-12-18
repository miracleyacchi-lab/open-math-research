#!/usr/bin/env python3
"""Audit whether each nested ticket can feed the generic reserved-successor constructor.

This reports the actual three marked regions separately: direct donor rows,
ordinary coordinates that must remain physical rows of the successor head,
and external free completion/ordinary coordinates. It does not check ranks.
"""
import collections, hashlib, json, pathlib, sys
data=pathlib.Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest()=="ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f"
d=json.loads(data)
a,b,c,R=(d[k] for k in ('a','b','c','rank'))
assert (a,b,c,R)==(15,66,118,593)
M=d['owner_counts']
start=[0]
for count in M:start.append(start[-1]+count)
owner=[i for i,count in enumerate(M) for _ in range(count)]
sizes=collections.Counter()
reserve=collections.Counter()
per_g=collections.defaultdict(collections.Counter)
minmargin=b
for r in d['receivers']:
    g=r['g']
    for seat,cell in enumerate(r['slots']):
        nested=[t for t in cell['tickets'] if t['combination']]
        if not nested: continue
        assert len(nested)==1
        t=nested[0]
        u=t['owner']; v=(u+1)%a
        assert len({u,v,g})==3
        D=S=O=0
        rows=cell['completion']+[j for p in cell['tickets'] for j in [p['eval'],*p['pure']]]
        assert len(set(rows))==len(rows)
        for j in rows:
            i=owner[j]
            assert i!=g
            if i==u:D+=1
            elif i==v:S+=1
            else:O+=1
        assert D==len(t['pure'])+1
        # Orthogonal coordinate lifts need both quotient readouts on disjoint
        # coordinates, and the fixed successor owner must fit the reserved axes.
        margin=M[g]+M[v]-b
        assert margin>=0 and S<=b-M[g] and S<=M[v]
        minmargin=min(minmargin,margin)
        W,Q,_=d['data'][u]
        K=M[u]+M[v]-b
        killed=t['eval']-start[u]-W
        assert 0<=killed<Q<=K<=W
        assert t['combination']['dimension']==K-killed
        assert D+S+O+K-killed==b-M[g]
        sizes[(M[g],M[u],M[v])]+=1
        reserve[S]+=1
        per_g[g]['nested']+=1
        per_g[g]['reserved_tickets']+=bool(S)
        per_g[g]['reserved_rows']+=S
assert sum(sizes.values())==183 and sum(reserve.values())-reserve[0]==53
print(json.dumps(dict(nested=183,successor_owned_seats=53,successor_owned_rows=sum(k*v for k,v in reserve.items()),
 min_paired_head_margin=minmargin,size_shapes={','.join(map(str,k)):v for k,v in sorted(sizes.items())},
 reserved_count_histogram=dict(sorted(reserve.items())),per_receiver=dict(per_g)),sort_keys=True,indent=2))
