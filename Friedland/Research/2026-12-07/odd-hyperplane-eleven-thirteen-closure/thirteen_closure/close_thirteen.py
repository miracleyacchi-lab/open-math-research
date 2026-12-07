#!/usr/bin/env python3
"""Finite exact anchor certificates for all a=13 square widths."""
from pathlib import Path
import json
import local_schur as s

HERE=Path(__file__).resolve().parent
s.OUT=HERE/'thirteen_certificates';s.OUT.mkdir(exist_ok=True)
a=13;p=1009
def rank(m):return (a*m*m+a+2*m-3)//(a+2*m-2)
anchors=[m for m in range(a,782) if m<a+2 or rank(m)<rank(m-2)+a]
excluded={258:'actual torus certificate',781:'uniform odd grid'}
cases=[(a,m,6 if m%2==0 else 7,rank(m)) for m in anchors if m not in excluded]
results=[];failures=[]
for a,m,h,r in cases:
    for trial in range(8):
        try:
            results.append(s.one(a,m,h,r,p,trial));break
        except AssertionError as exc:
            fail=dict(a=a,m=m,h=h,r=r,trial=trial,error=str(exc));failures.append(fail)
            print('RETRY',json.dumps(fail),flush=True)
    else:raise AssertionError(('case failed',m))
    (HERE/'thirteen_results.json').write_text(json.dumps(results,indent=2)+'\n')
    (HERE/'thirteen_failures.json').write_text(json.dumps(failures,indent=2)+'\n')
print('ALL_A13_FINITE_ANCHORS_PASS',len(results),'blocks',sum(x['q'] for x in results),'retries',len(failures),flush=True)
