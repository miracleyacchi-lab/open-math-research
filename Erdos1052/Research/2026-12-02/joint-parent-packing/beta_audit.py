"""From the exact compatible-forest envelope derive a finite beta bound, then exhaust it."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
D=Path(__file__).parent
j=json.loads((D/'interval.json').read_text())
assert j['complete'] and j['remaining']==658 and j['beta1_remaining']==657
T=2-F(1,2**90);K=F(2**21+2,2**21+1)
rows=[]
for r in j['rows']:
    if r['beta1_survives']:continue
    u=F(r['upper'])/K
    assert u<T
    cap=(u/(T-u)).__floor__()
    assert cap==106119282
    def factor(n):
        out={};d=2
        while d*d<=n:
            while n%d==0:out[d]=out.get(d,0)+1;n//=d
            d=3 if d==2 else d+2
        if n>1:out[n]=out.get(n,0)+1
        return out
    tested=[]
    # v2(a) allowed by the literal parent statement: 20,24, or >=33.
    # v2(ord_beta(2))=v2(a)+1, so 2^(k+1)|beta-1.
    assert cap<2**34+1
    for k in (20,24):
        for m in range(1,(cap-1)//2**(k+1)+1):
            p=1+m*2**(k+1)
            if p%3!=2:continue
            ff=factor(p)
            assert p==__import__('math').prod(q**n for q,n in ff.items())
            if ff!={p:1}:
                tested.append(dict(k=k,m=m,p=p,prime=False,factors=ff));continue
            odd=p-1
            while odd%2==0:odd//=2
            z=pow(2,odd,p);v=0
            while z!=1:z=z*z%p;v+=1
            assert v!=k+1
            tested.append(dict(k=k,m=m,p=p,prime=True,v2ord=v))
    rows.append(dict(low_roots=r['low_roots'],u=str(u),T=str(T),beta_cap=cap,tested=tested))
assert len(rows)==1
result=dict(status='EXACT_BETA_CAP_BRANCH_EXCLUDED',newly_closed=1,remaining_prefixes=j['remaining']-1,candidate_count=sum(len(r['tested']) for r in rows),prime_candidates=sum(t['prime'] for r in rows for t in r['tested']),rows=rows)
(D/'beta_certificate.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(result['status'],result['candidate_count'],result['prime_candidates'],result['remaining_prefixes'])
