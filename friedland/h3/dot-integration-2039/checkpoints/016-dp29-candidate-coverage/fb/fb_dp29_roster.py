#!/usr/bin/env python3
"""Additional positive scalar construction screen, candidate superset only.
Exact input CandidateR2 is fixed by independent FB arithmetic lane.
This checks only existing theorem fastGrid's sufficient predicate.
"""
from pathlib import Path
from collections import Counter
import hashlib,json,time
from fb_dp29_candidate import expected,best,exact_fast
root=Path(__file__).resolve().parent
path=Path('/tmp/h3-dot-fb-window/CandidateR2.json')
raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()=="93452ae7eb1ffea320b33d146e2bbfd44795a96a33c237e5b368e0a4a8df6764"
R=json.loads(raw);start=time.monotonic();positive=[];rest=[];cnt=Counter();ct=Counter()
for n,(a,b,c,r,e) in enumerate(R):
    assert r==expected(a,b,c) and r+e==a*b
    L=a+b-2
    if c+6>2*L:continue
    assert 25<=a<=47 and a<=b<4*a and b<c and L+5<=c and 3*b<e and r<=5556
    ans=best(a,b,c)
    if ans is not None:
        k,w=ans;y=[(w>>(11*i))%2048 for i in range(a)]
        assert exact_fast(a,b,c,k,y)
        positive.append([a,b,c,r,e,k,hex(w)]);cnt[k]+=1;ct[a]+=1
    else:rest.append([a,b,c,r,e])
    if (n+1)%25000==0:print(n+1,'positive',len(positive),'rest',len(rest),'seconds',round(time.monotonic()-start,2),flush=True)
for name,value in [('fb_dp29_positive.json',positive),('fb_dp29_notcovered_mid.json',rest)]:
    data=json.dumps(value,separators=(',',':'))+'\n';(root/name).write_text(data)
    print(name,len(value),hashlib.sha256(data.encode()).hexdigest(),flush=True)
print('total_mid',len(positive)+len(rest),'positive',len(positive),'by_k',dict(cnt),'by_a',dict(ct),'elapsed',time.monotonic()-start)
