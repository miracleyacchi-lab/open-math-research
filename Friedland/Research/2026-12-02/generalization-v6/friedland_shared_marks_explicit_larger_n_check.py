#!/usr/bin/env python3
"""Large-n original-Jacobian exact finite modular regression for F028."""
import json,time
from friedland_shared_marks_fully_explicit_probe import run
cases=[(6,2,2,1009),(6,2,4,101),(7,1,5,103),(8,1,2,1009)]
results=[]
for n,t,s,p in cases:
 ts=time.time(); v=run(n,t,s,'power',p)
 v['field']=p;v['duration_sec']=round(time.time()-ts,3)
 print(json.dumps(v,ensure_ascii=False),flush=True)
 results.append(v)
open('/mnt/data/friedland_shared_marks_explicit_larger_n_results.json','w').write(json.dumps(results,ensure_ascii=False,indent=2))
assert all(v['full'] for v in results)
print('FOUR_LARGER_N_EXACT_FINITE_CERTIFICATES_VERIFIED',flush=True)
