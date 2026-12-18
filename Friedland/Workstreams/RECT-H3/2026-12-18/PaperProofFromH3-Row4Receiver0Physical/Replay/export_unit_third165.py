#!/usr/bin/env python3
"""Emit affine-run unit third marks in the exact pinned unitMarks order."""
import argparse
from collections import Counter
from itertools import groupby
from pathlib import Path
import json
import hashlib
import re

p=argparse.ArgumentParser()
p.add_argument("audit",type=Path)
p.add_argument("segmented",type=Path)
p.add_argument("middle",type=Path)
p.add_argument("output",type=Path)
p.add_argument("report",type=Path)
a=p.parse_args()
def sha(b): return hashlib.sha256(b).hexdigest()
raw=a.audit.read_bytes()
assert sha(raw)=="b5cade1a008b1113f4f9124602ce746c3e8252b637bdd74416c37165efdd21ab"
doc=json.loads(raw)
mid=a.middle.read_bytes()
seg=a.segmented.read_bytes()
assert sha(mid)==doc["unit_lean_sha256"]
assert sha(seg)==doc["segmented_sha256"]
source=re.search(r"^\|\s*⟨0,_⟩\s*=>\s*#\[([0-9,]+)\]",seg.decode(),re.M)
assert source
bs=[int(s) for s in source[1].split(",")]
axis=[bs[j//16]//64**(j%16)%64 for j in range(593)]
assert max(axis)<39
stats=Counter()
items=[]
part=[
'''import SplitThirdSegments163

namespace RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split163
noncomputable section

/-- A forward run is a consecutive segment of ordinary completion
marks. A constant run is a ticket evaluation reused for all of its
earlier/core/plain derivative rows. -/
structure ThirdRun where
  first : ℕ
  count : ℕ
  forward : Bool

def ThirdRun.raw (r : ThirdRun) (i : ℕ) : ℕ :=
  r.first+(if r.forward then i else 0)

def ThirdRun.expand (r : ThirdRun) : List ℕ :=
  (List.range r.count).map r.raw

def unitThirdRuns : Fin 30 → List ThirdRun
''']
for i,row in enumerate(doc["rows"]):
    s=row["seat"]
    labs=row["third_labels"]
    kinds=row["row_kinds"]
    assert len(labs)==len(kinds)==27
    c=sum(x=="completion" for x in kinds)
    assert kinds[:c]==["completion"]*c and "completion" not in kinds[c:]
    runs=[]
    start=0
    while start<c:
        end=start+1
        while end<c and labs[end]==labs[end-1]+1:
            end+=1
        runs.append((labs[start],end-start,True))
        start=end
    for lab,xx in groupby(labs[c:]):
        repeats=len(list(xx))
        runs.append((lab,repeats,False))
    out=[b+(j if f else 0) for b,n,f in runs for j in range(n)]
    assert out==labs
    tested=[b+(j if f else 0) for b,n,f in runs for j in range(n if f else 1)]
    assert len(tested)==len(set(tested))
    assert all(39<=j<553 and axis[j]==s for j in tested)
    stats["total_rows"]+=len(labs)
    stats["checked_label_per_run"]+=len(tested)
    stats["runs"]+=len(runs)
    stats["forward_runs"]+=sum(f for b,n,f in runs)
    stats["constant_runs"]+=sum(not f for b,n,f in runs)
    stats["unit_seats"]+=1
    items.append(s)
    lit=",".join(f"⟨{b},{n},{str(f).lower()}⟩" for b,n,f in runs)
    part.append(f"| {i} => [{lit}]\n")
part.append("| _ => []\n\n")
assert stats["total_rows"]==810 and stats["checked_label_per_run"]==415
part.append("def unitThirdSlot : Fin 30 → Fin 39 := !["+ ",".join(map(str,items))+"]\n")
part.append('''
def unitThirdLabels (s : Fin 30) : List ℕ :=
  (unitThirdRuns s).flatMap ThirdRun.expand

def unitThirdLookup (n : ℕ) : ℕ :=
  (thirdBlocks 0)[n / 16]! / 64 ^ (n % 16) % 64 % 39

def rawUnitOK (seat n : ℕ) : Bool :=
  decide (39 ≤ n) && decide (n < 553) && (unitThirdLookup n == seat)

def affineRunOK (seat : ℕ) (r : ThirdRun) : Bool :=
  if r.forward then (List.range r.count).all (fun i => rawUnitOK seat (r.raw i))
  else rawUnitOK seat r.first

def unitThirdCheck (s : Fin 30) : Bool :=
  (unitThirdLabels s).length == 27 &&
    (unitThirdRuns s).all (affineRunOK (unitThirdSlot s).val)

set_option maxHeartbeats 1000000 in
theorem unit_third_check (s : Fin 30) : unitThirdCheck s=true := by
  fin_cases s <;> decide +kernel

private theorem affineRunOK_sound {seat n : ℕ} {r : ThirdRun}
    (h : affineRunOK seat r=true) (hn : n∈r.expand) : rawUnitOK seat n=true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
  unfold affineRunOK at h
  by_cases hf : r.forward
  · have h' : (List.range r.count).all (fun k => rawUnitOK seat (r.raw k))=true := by
      simpa only [if_pos hf] using h
    exact List.all_eq_true.mp h' i hi
  · simpa [ThirdRun.raw,hf] using h

theorem unit_third_labels_length (s : Fin 30) : (unitThirdLabels s).length=27 := by
  have h := (Bool.and_eq_true_iff.mp (unit_third_check s)).1
  simpa only [Nat.beq_eq_true_eq] using h

theorem unit_third_raw_ok (s : Fin 30) (n : ℕ) (hn : n∈unitThirdLabels s) :
    39≤n ∧ n<553 ∧ unitThirdLookup n=(unitThirdSlot s).val := by
  obtain ⟨r,hr,hmem⟩ := List.mem_flatMap.mp hn
  have h := affineRunOK_sound
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (unit_third_check s)).2 r hr) hmem
  simp only [rawUnitOK,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

def unitThirdMark (s : Fin 30) (j : Fin 27) : Fin 593 :=
  let h : j.val<(unitThirdLabels s).length := (unit_third_labels_length s).symm ▸ j.isLt
  let n := (unitThirdLabels s)[j.val]'h
  ⟨n,lt_trans (unit_third_raw_ok s n (List.getElem_mem h)).2.1 (by decide)⟩

theorem unit_third_mark_facts (s : Fin 30) (j : Fin 27) :
    39≤(unitThirdMark s j).val ∧ (unitThirdMark s j).val<553 ∧
      thirdAssigned 0 (unitThirdMark s j)=unitThirdSlot s := by
  let h : j.val<(unitThirdLabels s).length := (unit_third_labels_length s).symm ▸ j.isLt
  let n := (unitThirdLabels s)[j.val]'h
  have hn := unit_third_raw_ok s n (List.getElem_mem h)
  exact ⟨hn.1,hn.2.1,Fin.ext hn.2.2⟩

#print axioms unit_third_check
#print axioms unit_third_mark_facts
end
end RectangularH3.SmallWide.Split165
''')
image="".join(part)
a.output.write_text(image)
r=dict(audit_sha256=sha(raw),segmented_sha256=sha(seg),unit_middle_sha256=sha(mid),
       lean_sha256=sha(image.encode()),counts=dict(stats),fixed_unit_slots=items,
       entire_810_row_order_equal=True,all_415_distinct_mark_assignments_correct=True)
a.report.write_text(json.dumps(r,indent=2)+"\n")
print(json.dumps(stats,sort_keys=True))

