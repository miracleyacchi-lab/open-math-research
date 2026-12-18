#!/usr/bin/env python3
"""Emit receiver-1 unit-seat THIRD proof data only, preserving literal order."""
import argparse
from collections import Counter
from itertools import groupby
from pathlib import Path
import hashlib
import json
import re

p=argparse.ArgumentParser()
p.add_argument("receipt",type=Path)
p.add_argument("segmented",type=Path)
p.add_argument("output",type=Path)
p.add_argument("report",type=Path)
a=p.parse_args()
def sha(b): return hashlib.sha256(b).hexdigest()
raw=a.receipt.read_bytes()
assert sha(raw)=="ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f"
doc=json.loads(raw)
assert (doc["a"],doc["b"],doc["c"],doc["rank"])==(15,66,118,593)
seg=a.segmented.read_bytes()
g=1
rr=doc["receivers"][g]
assert len(rr["slots"])==rr["e"]==39 and rr["K"]==26
m=doc["owner_counts"]
start=[sum(m[:i]) for i in range(15)]
owner=[i for i,n in enumerate(m) for _ in range(n)]
source=re.search(r"^\|\s*⟨1,_⟩\s*=>\s*#\[([0-9,]+)\]",seg.decode(),re.M)
assert source
bs=[int(s) for s in source[1].split(",")]
axis=[bs[j//16]//64**(j%16)%64 for j in range(593)]
assert len(bs)==38 and max(axis)<39
rows=[]
tot=Counter()
part=[
'''import SplitGenericThirdRuns168

namespace RectangularH3.SmallWide.Split168
open RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open Matrix
noncomputable section

/-- The 28 genuine unit-only receiver-1 tickets, with their receipt
order (completion marks, then eval followed by its pure derivatives). -/
def r1CompactRuns : Fin 28 → List ThirdRun
''']
slots=[]
def ink(i,j,k,q,mask):
    return (i+2+(j<k+q and (mask>>j)&1))%15
for s,sl in enumerate(rr["slots"]):
    if any(t["combination"] is not None for t in sl["tickets"]):
        continue
    comp=sl["completion"]
    labs_type=[(j,j,"completion") for j in comp]
    for t in sl["tickets"]:
        ev=t["eval"]
        i=t["owner"]
        k,q,mask=doc["data"][i]
        d=doc["degree"][i]
        v=ev-start[i]
        assert owner[ev]==i
        labs_type.append((ev,ev,"eval_ordinary"))
        for mid in t["pure"]:
            assert owner[mid]==i and mid!=ev
            u=mid-start[i]
            if k<=v<k+q:
                assert k<=u<v
                kind="earlier_tail"
                assert ink(i,u,k,q,mask)==g
            else:
                lo,hi=(0,k) if v<k else (k+q,m[i])
                assert u in [j for j in range(lo,hi) if j!=v][:d]
                kind="core" if v<k else "plain"
                assert ink(i,min(u,v),k,q,mask)==g
            labs_type.append((mid,ev,kind))
    labels=[ev for mid,ev,_ in labs_type]
    mid_labels=[mid for mid,ev,_ in labs_type]
    assert len(labels)==len(set(mid_labels))==26
    assert min(labels+mid_labels)>=79 and max(labels+mid_labels)<593
    assert set(labels)=={j for j,sj in enumerate(axis) if sj==s and j>=79} or s==0
    assert all(axis[ev]==s for ev in labels)
    c=len(comp)
    runs=[]
    start_c=0
    while start_c<c:
        end=start_c+1
        while end<c and labels[end]==labels[end-1]+1:
            end+=1
        runs.append((labels[start_c],end-start_c,True))
        start_c=end
    for lab,xx in groupby(labels[c:]):
        runs.append((lab,len(list(xx)),False))
    decoded=[b+(j if f else 0) for b,n,f in runs for j in range(n)]
    assert decoded==labels
    checked=[b+(j if f else 0) for b,n,f in runs for j in range(n if f else 1)]
    assert len(set(checked))==len(checked)
    assert all(79<=j<593 and axis[j]==s for j in checked)
    descriptor=",".join(f"⟨{b},{n},{str(f).lower()}⟩" for b,n,f in runs)
    part.append(f"| {len(slots)} => [{descriptor}]\n")
    slots.append(s)
    rows.append(dict(seat=s,mid=mid_labels,eval=labels,
                     kind=[k for a,b,k in labs_type],runs=runs))
    tot["seats"]+=1
    tot["rows"]+=len(labels)
    tot["distinct_physical_marks"]+=len(checked)
    tot["runs"]+=len(runs)
    tot.update(k for _,__,k in labs_type)
    tot["wrong_if_middle_as_third"]+=sum(axis[mi]!=s for mi,ev,k in labs_type)
part.append("| _ => []\n\n")
assert tot["seats"]==28 and tot["rows"]==728 and tot["distinct_physical_marks"]==348
part.append("def r1CompactSlots : Fin 28 → Fin 39 := !["+ ",".join(map(str,slots))+"]\n")
part.append('''
def r1CompactThird : ThirdSeatRuns (1:Fin 15) 28 26 := ⟨r1CompactSlots,r1CompactRuns⟩

set_option maxHeartbeats 1000000 in
theorem r1_third_check (s : Fin 28) : r1CompactThird.check s=true := by
  fin_cases s <;> decide +kernel

def unit1Third (s : Fin 28) (j : Fin 26) : Fin 593 :=
  r1CompactThird.mark r1_third_check s j

theorem unit1Third_facts (s : Fin 28) (j : Fin 26) :
    outsideNumber 1 (unit1Third s j).val ∧
      thirdAssigned 1 (unit1Third s j)=r1CompactSlots s :=
  r1CompactThird.mark_facts r1_third_check s j

theorem unit1_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 1,vecMul (z t.val) G=axis (thirdAssigned 1 t.val))
    (s : Fin 28) (j : Fin 26) : vecMul (z (unit1Third s j)) G=axis (r1CompactSlots s) :=
  r1CompactThird.factor_of_full r1_third_check z G hfull s j

#print axioms r1_third_check
#print axioms unit1Third_facts
#print axioms unit1_third_of_full
end
end RectangularH3.SmallWide.Split168
''')
image="".join(part)
a.output.write_text(image)
a.report.write_text(json.dumps(dict(pin=doc["commit"],receipt_sha256=sha(raw),
    segmented_sha256=sha(seg),lean_sha256=sha(image.encode()),counts=dict(tot),
    unit_slots=slots,ordered_rows=rows),indent=2)+"\n")
print(json.dumps(tot,sort_keys=True))

