#!/usr/bin/env python3
from pathlib import Path
import json
import local_schur as s
H=Path(__file__).resolve().parent
s.OUT=H/'thirteen_certificates'
results=json.loads((H/'thirteen_results.json').read_text())
for a,m,h,r in [(13,16,6,78),(13,55,7,325)]:
    results.append(s.one(a,m,h,r,1009,0))
results.sort(key=lambda x:x['m'])
(H/'thirteen_results.json').write_text(json.dumps(results,indent=2)+'\n')
print('ALL_A13_ANCHORS_DIRECT_EXCEPT_TORUS_GRID',len(results),'blocks',sum(x['q'] for x in results),'cross',sum(x['q']*(x['q']-1) for x in results),flush=True)
