#!/usr/bin/env python3
"""Split audited manifests by module and sealed source/object identity."""
import csv
from pathlib import Path
import sys
baseline, current, outdir = map(Path,sys.argv[1:])
def manifest(p):
    with p.open(encoding="utf-8",newline="") as f:
        r=csv.DictReader(f,delimiter="\t")
        return r.fieldnames,list(r)
fields, old = manifest(baseline)
got, current = manifest(current)
assert fields==got
known={r["module"]:(r["source_sha256"],r["object_sha256"]) for r in old}
reused=[]; new=[]; seen=set()
for r in current:
    n=r["module"]
    pair=(r["source_sha256"],r["object_sha256"])
    if n in seen:
        raise SystemExit(f"duplicate receipt for {n}")
    seen.add(n)
    if n in known:
        if pair!=known[n]:
            raise SystemExit(f"refusing changed object/source for frozen module {n}")
        reused.append(r)
    else:
        new.append(r)
for filename, rows in (("ACCEPTANCE.tsv",new),("REUSED.tsv",reused)):
    with (outdir/filename).open("w",encoding="utf-8",newline="") as f:
        w=csv.DictWriter(f,fields,delimiter="\t",lineterminator="\n")
        w.writeheader();w.writerows(rows)
print(f"new={len(new)} unchanged={len(reused)}")
