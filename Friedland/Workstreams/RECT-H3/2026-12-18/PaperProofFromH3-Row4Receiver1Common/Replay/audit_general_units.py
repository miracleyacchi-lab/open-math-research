"""Exact replay of the generic semantic unit-row rule on the pinned format."""
import hashlib,json,sys
from collections import Counter
from pathlib import Path
b=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(b).hexdigest()=="ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f"
p=json.loads(b)
n=p["a"]
offset=[0]
for v in p['owner_counts']:offset.append(offset[-1]+v)
allc=Counter()
for r in p['receivers']:
    g=r['g']
    c=Counter()
    for s in r['slots']:
        if any(t['combination'] is not None for t in s['tickets']):continue
        c['seats']+=1
        mids=[*s['completion']]
        c['ordinary']+=len(mids)
        for t in s['tickets']:
            i=t['owner']
            e=t['eval']-offset[i]
            w,q,mask=p['data'][i]
            owner=p['owner_counts'][i]
            d=owner+p['owner_counts'][(i+1)%n]-p['b']
            assert 0<=e<owner
            mids.append(t['eval'])
            c['ordinary']+=1
            for raw in t['pure']:
                l=raw-offset[i]
                if e<w:
                    lo,hi=0,w
                    kind='leading'
                elif e<w+q:
                    lo,hi=w,w+q
                    kind='earlier'
                else:
                    lo,hi=w+q,owner
                    kind='trailing'
                assert lo<=l<hi and l!=e
                if kind=='earlier':
                    assert l<e and e-w<=d<=w
                    ink=l
                else:
                    assert (l-lo if l<e else l-lo-1)<d<=hi-lo-1
                    ink=min(l,e)
                assert (i+2+int(ink<w+q and ((mask>>ink)&1)))%n==g
                mids.append(raw)
                c[kind]+=1
        assert len(mids)==len(set(mids))==r['K']
        assert all(0<=k<offset[-1] and not offset[g]<=k<offset[g+1] for k in mids)
    print(g,json.dumps(dict(sorted(c.items()))))
    allc.update(c)
print('total',json.dumps(dict(sorted(allc.items()))))
