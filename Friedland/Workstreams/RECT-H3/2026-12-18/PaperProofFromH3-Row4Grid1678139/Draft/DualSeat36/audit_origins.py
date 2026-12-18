#!/usr/bin/env python3
"""Exact checks of integer label combinatorics, not Lean validation."""
from pathlib import Path
import json
A = Path('/tmp/h3-paired-general186/two')
D = json.loads((A/'Pinned17128Geometry.json').read_bytes())
S = json.loads((A/'Seat36Geometry.json').read_bytes())
assert D['receivers'][1]['slots'][36] == S
m = D['owner_counts']
s=[sum(m[:i]) for i in range(18)]
assert D['offset'] == 2 and s[-1] == 722
tags=[]
for X in S['tickets']:
    i=X['owner']; first=s[i]; k,q,mask = D['data'][i]
    ev=X['eval']-first
    assert k <= ev < k+q and D['degree'][i] == 14
    trueInk=lambda u:(i+2+((mask>>u)&1))%17
    assert trueInk(ev) == 1
    assert all(trueInk(x-first)==1 and k<=x-first<ev for x in X['pure'])
    x=X['combination']
    assert x['earlier']==list(range(first+k,first+ev))
    assert x['core']==list(range(first,first+k))
    assert x['dimension']==14-(ev-k)
    tags += [X['eval']] * (1+len(X['pure'])+x['dimension'])
tags += S['completion']
assert len(tags)==29 and tags == [719]*11+[678]*9+list(range(539,548))
assert set(tags).isdisjoint(range(s[0],s[2]))   # predecessor 0 and receiver 1
print('14 earlier-tail pure, 11 ordinary pure, 4 actual mixed, original third labels 29/29.')
