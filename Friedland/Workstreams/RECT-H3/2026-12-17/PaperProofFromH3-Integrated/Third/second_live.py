#!/usr/bin/env python3
"""Select live WIDTHFREE_SECOND exact endpoint witnesses; not a rank replay."""
import hashlib, json, sys
from pathlib import Path
rows=[json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()
      if line.startswith("[")]
assert len(rows)==349
live=[]
ids=set()
for a,b,E,k,c,seed,covered,rank in rows:
    L=a+b-2
    assert 7<=a<=b<350 and L<c<(a-1)*(b-1)
    assert E==a*b*L//(L+c) and 3*b<2*E<=4*b
    assert rank==c*(E-L)
    assert (a,b,E) not in ids
    ids.add((a,b,E))
    if a>=13 and c>=L+5:
        live.append([a,b,E,k,c,seed,covered,rank])
print("width-free SECOND stored residual endpoints",len(rows))
print("direct master-row-3 SECOND endpoints",len(live),
      "verified compressed columns",sum(z[-1] for z in live))
print("sha256 of clipped SECOND rows",hashlib.sha256(
    "".join(json.dumps(x,separators=(",",":"))+"\n" for x in live).encode()).hexdigest())
