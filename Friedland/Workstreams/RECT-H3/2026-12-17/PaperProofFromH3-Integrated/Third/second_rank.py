#!/usr/bin/env python3
from pathlib import Path
import json, runpy, sys
p=Path(sys.argv[1])
chain=runpy.run_path(sys.argv[2])["chain"]
rows=[json.loads(line) for line in p.read_text().splitlines() if line.startswith("[")]
tested=[]
for a,b,E,k,c,seed,count,rank in rows:
    if a<13 or c<a+b+3:
        continue
    assert E==a*b*(a+b-2)//(a+b+c-2)
    assert rank==c*(E-a-b+2)
    assert chain(a,b,c,seed) is None, (a,b,E,c,seed)
    tested.append([a,b,E,k,c,seed,count,rank])
    print(json.dumps(tested[-1],separators=(",",":")),flush=True)
assert len(tested)==49 and sum(z[-1] for z in tested)==154879
print("PASS",len(tested),sum(z[-1] for z in tested),flush=True)
