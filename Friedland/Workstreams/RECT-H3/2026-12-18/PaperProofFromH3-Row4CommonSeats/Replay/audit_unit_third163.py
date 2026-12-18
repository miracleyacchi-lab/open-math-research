#!/usr/bin/env python3
"""Audit the third-axis source of each receiver-0 UNIT seat row exactly.

Input order is exactly SplitPilotUnit0_162: completions, then for each
ticket its evaluation ordinary, then the listed pure derivatives. The
ordinary and completion use their own label twice, while a pure derivative
uses the donor label in the middle and the ticket's evaluation in the third.
No rank computations.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

p=argparse.ArgumentParser()
p.add_argument("receipt",type=Path)
p.add_argument("segments",type=Path)
p.add_argument("unit_lean",type=Path)
p.add_argument("output",type=Path)
a=p.parse_args()

def digest(blob):
    return hashlib.sha256(blob).hexdigest()

raw=a.receipt.read_bytes()
assert digest(raw)=="ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f"
r=json.loads(raw)
assert (r["a"],r["b"],r["c"],r["rank"])==(15,66,118,593)
segment_raw=a.segments.read_bytes()
match=re.search(r"^\|\s*⟨0,_⟩\s*=>\s*#\[([0-9,]+)\]",segment_raw.decode(),re.M)
assert match
blocks=[int(b) for b in match[1].split(",")]
assert len(blocks)==38
digits=[blocks[j//16]//64**(j%16)%64 for j in range(593)]
assert max(digits)<39
unit_raw=a.unit_lean.read_bytes()
middle_order={int(s): list(map(int,seq.split(","))) for s,seq in re.findall(
    r"def unit([0-9]+) : List ℕ := \[([0-9,]+)\]",unit_raw.decode()
)}
assert len(middle_order)==30
ix_order=re.search(r"def slots : Fin 30 → Fin 39 := !\[([0-9,]+)\]",unit_raw.decode())
assert ix_order
assert list(middle_order)==list(map(int,ix_order[1].split(",")))

g=0
M=r["owner_counts"]
starts=[sum(M[:i]) for i in range(len(M))]
owner=[i for i,m in enumerate(M) for _ in range(m)]
assert len(owner)==593
summary=Counter()
out=[]
for s,cell in enumerate(r["receivers"][g]["slots"]):
    if any(t["combination"] is not None for t in cell["tickets"]):
        assert s not in middle_order
        continue
    ordered=[(j,j,"completion") for j in cell["completion"]]
    for ticket in cell["tickets"]:
        i=ticket["owner"]
        e=ticket["eval"]
        lo=starts[i]
        assert owner[e]==i
        ordered.append((e,e,"eval_ordinary"))
        k,q,mask=r["data"][i]
        d=r["degree"][i]
        v=e-lo
        for middle in ticket["pure"]:
            assert owner[middle]==i and middle!=e
            u=middle-lo
            if k<=v<k+q:
                assert k<=u<v
                ink=u
                kind="earlier_tail"
            else:
                begin,end=(0,k) if v<k else (k+q,M[i])
                assert u in [j for j in range(begin,end) if j!=v][:d]
                ink=min(u,v)
                kind="core" if v<k else "plain"
            assert (i+2+(ink<k+q and ((mask>>ink)&1)))%15==g
            ordered.append((middle,e,kind))
    assert len(ordered)==27
    assert [m for m,e,k in ordered]==middle_order[s], "order changed from middle proof"
    assert len({m for m,e,k in ordered})==27
    assert all(39<=m<593 and owner[e] not in (0,14) for m,e,k in ordered)
    assert all(digits[e]==s for m,e,k in ordered)
    summary["seats"]+=1
    summary["rows"]+=len(ordered)
    summary["distinct_third_marks_over_unit_seats"]+=len({e for m,e,k in ordered})
    summary.update(k for m,e,k in ordered)
    summary["wrong_if_middle_used_as_third"]+=sum(digits[m]!=s for m,e,k in ordered)
    out.append(dict(seat=s,
                    middle_labels=[m for m,e,k in ordered],
                    third_labels=[e for m,e,k in ordered],
                    row_kinds=[k for m,e,k in ordered],
                    wrong_if_middle_used_as_third=sum(digits[m]!=s for m,e,k in ordered)))
assert summary["seats"]==30 and summary["rows"]==810
assert [row["seat"] for row in out]==list(middle_order)
rpt=dict(commit=r["commit"],receipt_sha256=digest(raw),segmented_sha256=digest(segment_raw),
         unit_lean_sha256=digest(unit_raw),summary=dict(summary),rows=out)
a.output.write_text(json.dumps(rpt,indent=2)+"\n")
print(json.dumps(summary,sort_keys=True))

