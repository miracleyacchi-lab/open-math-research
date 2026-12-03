#!/usr/bin/env python3
"""Original full 3-factor Jacobian, deterministic F028 factors, exact GF(p).
Computational finite certificates only; no claim for universal n,t,s.
"""
import json, time
from friedland_shared_marks_fully_explicit_probe import run
cases=[(3,3,2,101),(3,4,2,103),(3,5,2,1009),(4,3,2,101),(4,3,3,103),(5,3,2,101),(5,3,3,103),(5,3,4,1009)]
results=[]
for n,t,s,p in cases:
 tic=time.time()
 d=run(n,t,s,'power',p)
 d['field']=p;d['duration_sec']=round(time.time()-tic,3)
 print(json.dumps(d,ensure_ascii=False),flush=True)
 results.append(d)
open('/mnt/data/friedland_shared_marks_explicit_extended_t_results.json','w').write(json.dumps(results,ensure_ascii=False,indent=2))
assert all(x['full'] for x in results)
print('ALL_EXTENDED_T_EXPLICIT_FINITE_CERTIFICATES_VERIFIED',flush=True)
