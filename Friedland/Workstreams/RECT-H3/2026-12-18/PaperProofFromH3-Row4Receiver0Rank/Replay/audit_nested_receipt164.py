#!/usr/bin/env python3
"""Audit the nine exact nested rows of receiver 0, including physical roles."""
from collections import Counter
import argparse
import hashlib
import json
from pathlib import Path
import re

p=argparse.ArgumentParser()
p.add_argument("receipt",type=Path)
p.add_argument("segments",type=Path)
p.add_argument("output",type=Path)
a=p.parse_args()
def sha(b):
    return hashlib.sha256(b).hexdigest()
rb=a.receipt.read_bytes()
assert sha(rb)=="ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f"
r=json.loads(rb)
assert (r["a"],r["b"],r["c"],r["rank"])==(15,66,118,593)
pinned=r["receivers"][0]
seg=a.segments.read_bytes()
match=re.search(r"^\|\s*⟨0,_⟩\s*=>\s*#\[([0-9,]+)\]",seg.decode(),re.M)
assert match
blocks=[int(s) for s in match[1].split(",")]
assert len(blocks)==38
slot=[blocks[j//16]//(64**(j%16))%64 for j in range(593)]
assert max(slot)<39
M=r["owner_counts"]
start=[sum(M[:i]) for i in range(15)]
owner=[i for i,n in enumerate(M) for _ in range(n)]
def ink(i,l):
    k,q,mask=r["data"][i]
    return (i+2+(l<k+q and ((mask>>l)&1)))%15
counts=Counter()
seats=[]
for sid,rec in enumerate(pinned["slots"]):
    nested=[t for t in rec["tickets"] if t["combination"] is not None]
    expected=sid in range(8,14) or sid in range(25,28)
    if not nested:
        assert not expected
        continue
    assert len(nested)==1 and expected
    t=nested[0]
    i=t["owner"]
    e=t["eval"]
    cb=t["combination"]
    d=r["degree"][i]
    k,q,_=r["data"][i]
    h=e-start[i]-k
    others=[x for x in rec["tickets"] if x is not t]
    assert owner[e]==i and 0<=h<q<=d<=k
    assert ink(i,k+h)==0
    assert cb["earlier"]==list(range(start[i]+k,e))
    assert cb["core"]==list(range(start[i],start[i]+k))
    assert cb["dimension"]==d-h
    assert t["pure"]==[j for j in cb["earlier"] if ink(i,j-start[i])==0]
    if sid in range(8,14):
        u=sid-8
        assert (i,e,h)==(13,528+u,u)
        assert len(others)==0
        assert rec["completion"]==list(range(135+12*u,147+12*u))
        repair=[(j,e,"eval_ordinary" if j==e else "earlier_tail") for j in range(528,529+u)]
        successor=[]
    else:
        v=sid-25
        assert (i,e,h)==(12,495+v,7+v)
        assert len(others)==1
        ot=others[0]
        oe=549+v
        assert (ot["owner"],ot["eval"])==(13,oe)
        assert ot["pure"]==[j for j in range(538,553) if j!=oe]
        assert all(ink(13,min(j,oe)-start[13])==0 for j in ot["pure"])
        assert rec["completion"]==list(range(385+5*v,390+5*v))
        repair=[(j,e,"eval_ordinary" if j==e else "earlier_tail") for j in range(e,494,-1)]
        successor=[(j,oe,"successor_ordinary" if j==oe else "successor_plain")
                   for j in range(538,553)]
    assert sorted(j for j,ev,f in repair)==sorted([e,*t["pure"]])
    combination=[(None,e,"combined_core") for _ in range(cb["dimension"])]
    completion=[(j,j,"completion") for j in rec["completion"]]
    ordered=repair+combination+successor+completion
    assert len(ordered)==27
    units=[j for j,ev,f in ordered if j is not None]
    assert len(set(units))==len(units) and not (set(units)&set(cb["core"]))
    assert all(39<=ev<553 and slot[ev]==sid for j,ev,f in ordered)
    physical={ev for j,ev,f in ordered}
    assert physical=={j for j,s in enumerate(slot) if s==sid}
    original=completion.copy()
    for v in rec["tickets"]:
        ve=v["eval"]
        original.append((ve,ve,"eval_ordinary" if v is t else "successor_ordinary"))
        original.extend((j,ve,"earlier_tail" if v is t else "successor_plain")
                        for j in v["pure"])
        if v is t:
            original.extend(combination)
    assert Counter(original)==Counter(ordered)
    counts["seats"]+=1
    counts["rows"]+=len(ordered)
    counts["third_occupancy"]+=len(physical)
    counts.update(kind for _,_,kind in ordered)
    counts["wrong_third_from_middle"]+=sum(slot[j]!=sid for j,ev,f in ordered if j is not None)
    seats.append(dict(slot=sid,owner=i,tail_zero_based=h,eval=e,
                      killed_earlier=cb["earlier"],delivered_earlier=t["pure"],
                      core_labels=cb["core"],third_occupancy=sorted(physical),
                      pin_order=original,middle_api_order=ordered))
assert counts["seats"]==9 and counts["rows"]==243
assert counts["third_occupancy"]==99
rpt=dict(paper=r["commit"],receipt_sha256=sha(rb),segments_sha256=sha(seg),
         counts=counts,seats=seats)
a.output.write_text(json.dumps(rpt,indent=2)+"\n")
print(json.dumps(counts,sort_keys=True))

