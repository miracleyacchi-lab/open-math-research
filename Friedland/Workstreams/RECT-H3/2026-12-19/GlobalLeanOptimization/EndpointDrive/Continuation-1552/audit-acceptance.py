#!/usr/bin/env python3
"""Report sealed hash metadata without re-running Lean."""
import hashlib
import json
from pathlib import Path
import re
import sys

root = Path(sys.argv[1]).resolve()
out = sys.stdout
print("area\tmodule\tverified\tstrict_seconds\tkernel_seconds\tstrict_peak_KiB\tkernel_peak_KiB\treceipt",file=out)
for p in sorted(root.rglob("*.accepted")):
    if p.relative_to(root).parts[0] in ("G29","Archives"):
        continue  # own sealed receipt map
    given = {}
    for line in p.read_text().splitlines():
        if not re.fullmatch(r"[0-9a-f]{64}\s+.+",line):
            continue
        h, name = line.split(maxsplit=1)
        name = name.lstrip("*")
        o = next((d/name for d in (p.parent.parent,p.parent,root) if (d/name).is_file()),None)
        if o is None or hashlib.sha256(o.read_bytes()).hexdigest() != h:
            raise SystemExit(f"unverified hash: {p}: {name}")
        given[Path(name).name]=o
    def metrics(kind):
        m = next((v for k,v in given.items() if k.endswith(("."+kind,"."+kind+".log"))),None)
        if m is None:
            raise SystemExit(f"missing {kind} log: {p}")
        s = m.read_text()
        if re.search(r"sorryAx|Lean.ofReduceBool|native_decide", s):
            raise SystemExit(f"unapproved proof path: {m}")
        for l in reversed(s.splitlines()):
            try:
                j = json.loads(l)
            except json.JSONDecodeError:
                continue
            if isinstance(j,dict) and "exit" in j:
                if j["exit"] != 0: raise SystemExit(f"failed object: {m}")
                return str(j.get("wallSeconds","")),str(j.get("peakChildKiB",""))
        raise SystemExit(f"missing exit status: {m}")
    s,sp=metrics("strict")
    k,kp=metrics("kernel")
    print(p.relative_to(root).parts[0],p.stem,"strict+independent",s,k,sp,kp,p.relative_to(root),sep="\t",file=out)
