#!/usr/bin/env python3
"""Compare the historical 25 boundary names with exact selected-byte state."""
from pathlib import Path
import csv,sys
def parse(f):
    with Path(f).open() as h:return list(csv.DictReader(h,delimiter="\t"))
base,new,oldpins,out=sys.argv[1:]
S={r['module']:r['olean_sha256'] for r in parse(new)}
P={r['module']:r['old_expected_olean_sha256'] for r in parse(oldpins)}
with Path(out).open('w') as f:
    w=csv.writer(f,delimiter="\t",lineterminator="\n")
    w.writerow(["module","historical_0453_status","current_selected_status","current_olean_sha256"])
    for r in parse(base):
        m=r["module"]; h=S.get(m,""); status=r["recovery_status"]
        if not h: now="not selected"
        elif status=="original-source-only-first-frontier":
            now="newly selected at historical SHA" if P.get(m)==h else "newly selected (historical pin unavailable/different)"
        else: now="previously selected; preserve"
        w.writerow([m,status,now,h])
