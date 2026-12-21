#!/usr/bin/env python3
"""Arithmetic prospective overlap only. The official high consumer is not accepted."""
from hashlib import sha256
from pathlib import Path
import json
base=Path(__file__).parent
out={}
for f in (base/"latest-scope-and-cap.tsv",base/"hit-test-remainder.tsv"):
    rows=[];count=0
    for row in f.read_text().splitlines():
        a,b,c,r=map(int,row.split())
        L=a+b-2
        assert (a*b*c+L+c-1)//(L+c)==r
        E=a*b-r
        count+=1
        if (a>=13 and L+10<=E and 2*E<=3*b):
            rows.append((a,b,c,r,E-L))
    out[f.name]={"source_sha256":sha256(f.read_bytes()).hexdigest(),"total":count,
        "prospective_direct_high_hit":len(rows),"points":rows}
ext = []
for row in (base/"same-rank-transports.tsv").read_text().splitlines():
    a,b,c,d,r,in_roster,in_scope=map(int,row.split())
    if in_roster or not in_scope: continue
    E=a*b-r; L=a+b-2
    assert (a*b*d+L+d-1)//(L+d)==r and 2*b<E
    ext.append(a>=13 and L+10<=E and 2*E<=3*b)
out["external_latest_same_rank_right"]={"total":len(ext),"prospective_direct_high_hit":sum(ext)}
print(json.dumps(out,indent=2))
