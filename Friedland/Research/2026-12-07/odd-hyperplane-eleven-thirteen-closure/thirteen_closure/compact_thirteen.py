#!/usr/bin/env python3
from pathlib import Path
import json,hashlib
H=Path(__file__).resolve().parent
O=H/'compact';O.mkdir(exist_ok=True)
entries=[]
for path in sorted((H/'thirteen_certificates').glob('a13_m*_p1009.json')):
    C=json.loads(path.read_text())
    D={key:C[key] for key in ('a','m','h','r','p','q','k','nu','gamma','seed','trial','marks','core_rank','core_dimension','stack_rank','rank_trace','slack')}
    D['blocks']=[{key:B[key] for key in ('first_basis','t','s','y_tails','z_tails')} for B in C['blocks']]
    D['producer_full_certificate_sha256']=hashlib.sha256(path.read_bytes()).hexdigest()
    raw=json.dumps(D,separators=(',',':'),sort_keys=True)+'\n'
    (O/path.name).write_text(raw)
    entries.append(dict(file=path.name,sha256=hashlib.sha256(raw.encode()).hexdigest(),a=C['a'],m=C['m'],r=C['r']))
(O/'manifest.json').write_text(json.dumps(entries,indent=2)+'\n')
print('COMPACT_SAVED',len(entries),flush=True)
