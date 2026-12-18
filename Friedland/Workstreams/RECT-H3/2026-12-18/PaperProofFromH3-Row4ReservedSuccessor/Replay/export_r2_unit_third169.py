#!/usr/bin/env python3
"""Generate ordered literal and run-based third data; receiver 2 only."""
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
p.add_argument("literal",type=Path)
p.add_argument("runs",type=Path)
p.add_argument("audit",type=Path)
arg=p.parse_args()
def sha(b): return hashlib.sha256(b).hexdigest()
raw=arg.receipt.read_bytes()
assert sha(raw)=="ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f"
d=json.loads(raw)
assert (d["a"],d["b"],d["c"],d["rank"])==(15,66,118,593)
seg=arg.segmented.read_bytes()
g=2
rr=d["receivers"][g]
assert rr["e"]==39 and rr["K"]==27
m=d["owner_counts"]
start=[sum(m[:i]) for i in range(len(m))]
own=[i for i,n in enumerate(m) for _ in range(n)]
source=re.search(r"^\|\s*⟨2,_⟩\s*=>\s*#\[([0-9,]+)\]",seg.decode(),re.M)
assert source
bs=[int(s) for s in source[1].split(",")]
axis=[bs[j//16]//64**(j%16)%64 for j in range(593)]
assert len(bs)==38 and max(axis)<39
def receiver(i,j,k,q,mask): return (i+2+(j<k+q and ((mask>>j)&1)))%15
rows=[]
counts=Counter()
for slot,cell in enumerate(rr["slots"]):
    if any(t["combination"] is not None for t in cell["tickets"]):
        continue
    completion=cell["completion"]
    ordered=[(j,j,"completion") for j in completion]
    for t in cell["tickets"]:
        ev=t["eval"]
        i=t["owner"]
        k,q,mask=d["data"][i]
        deficiency=d["degree"][i]
        assert own[ev]==i
        v=ev-start[i]
        ordered.append((ev,ev,"eval_ordinary"))
        for mid in t["pure"]:
            assert own[mid]==i and mid!=ev
            u=mid-start[i]
            if k<=v<k+q:
                assert k<=u<v and receiver(i,u,k,q,mask)==g
                kind="earlier_tail"
            else:
                lo,hi=(0,k) if v<k else (k+q,m[i])
                assert u in [j for j in range(lo,hi) if j!=v][:deficiency]
                assert receiver(i,min(u,v),k,q,mask)==g
                kind="core" if v<k else "plain"
            ordered.append((mid,ev,kind))
    assert len(ordered)==27
    mid=[m for m,ev,t in ordered]
    eva=[ev for m,ev,t in ordered]
    assert len(set(mid))==27
    assert all(0<=ev<593 and own[ev] not in (1,2) and axis[ev]==slot for ev in eva)
    assert all(0<=x<593 and own[x]!=2 for x in mid)
    runs=[]
    j=0
    while j<len(completion):
        k=j+1
        while k<len(completion) and eva[k]==eva[k-1]+1:
            k+=1
        runs.append((eva[j],k-j,True))
        j=k
    for mark,rrun in groupby(eva[len(completion):]):
        runs.append((mark,len(list(rrun)),False))
    decoded=[a+(i if f else 0) for a,n,f in runs for i in range(n)]
    check=[a+(i if f else 0) for a,n,f in runs for i in range(n if f else 1)]
    assert decoded==eva and len(set(check))==len(check)
    assert all(own[j] not in (1,2) and axis[j]==slot for j in check)
    counts.update(kind for _,__,kind in ordered)
    counts["unit_seats"]+=1
    counts["rows"]+=len(eva)
    counts["runs"]+=len(runs)
    counts["distinct_checks"]+=len(check)
    counts["wrong_if_middle_as_third"]+=sum(axis[x]!=slot for x in mid)
    rows.append(dict(seat=slot,middle=mid,third=eva,types=[k for _,__,k in ordered],runs=runs))
assert counts["unit_seats"]==27 and counts["rows"]==729 and counts["distinct_checks"]==376
unit_slots=[r["seat"] for r in rows]
literal="import Mathlib.Tactic.FinCases\n\nnamespace RectangularH3.SmallWide.Split169\n\n"
literal+="def r2UnitSlots (s : Fin 27) : Fin 39 :=\n"
literal+="  ⟨( #["+ ",".join(map(str,unit_slots)) +"] : Array ℕ)[s.val]! % 39, Nat.mod_lt _ (by decide)⟩\n\n"
for name,selector in [("r2MiddleReceipt","middle"),("r2ThirdReceipt","third")]:
    literal+=f"def {name} (s : Fin 27) : List ℕ := match s.val with\n"
    literal+="".join(f"  | {i} => ["+",".join(map(str,r[selector]))+"]\n" for i,r in enumerate(rows))
    literal+="  | _ => []\n\n"
literal+="end RectangularH3.SmallWide.Split169\n"
part=[
'''import SplitGenericThirdRuns168
import SplitReceiver2UnitTable169
import SplitFullThirdSegments163

namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

/-- Receiver 2 only: 27 unit seats in exact completion-first receipt order. -/
def r2CompactSections : Fin 27 → List ThirdRun
''']
for i,row in enumerate(rows):
    enc=",".join(f"⟨{a},{n},{str(f).lower()}⟩" for a,n,f in row["runs"])
    part.append(f"  | {i} => [{enc}]\n")
part.append("  | _ => []\n")
part.append('''
def r2CompactThird : ThirdSeatRuns (2:Fin 15) 27 27 := ⟨r2UnitSlots,r2CompactSections⟩

set_option maxHeartbeats 1000000 in
theorem r2_third_check (s : Fin 27) : r2CompactThird.check s=true := by
  fin_cases s <;> decide +kernel

def unit2Third (s j : Fin 27) : Fin 593 :=
  r2CompactThird.mark r2_third_check s j

set_option maxHeartbeats 1000000 in
theorem r2_third_labels_receipt (s : Fin 27) :
    r2CompactThird.labels s=r2ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r2_third_mark_receipt (s j : Fin 27) :
    (unit2Third s j).val=(r2ThirdReceipt s)[j.val]! := by
  let h : j.val<(r2CompactThird.labels s).length :=
    (r2CompactThird.length_of_check s (r2_third_check s)).symm ▸ j.isLt
  have he := r2_third_labels_receipt s
  have h' : j.val<(r2ThirdReceipt s).length := he ▸ h
  change (r2CompactThird.labels s)[j.val]'h=(r2ThirdReceipt s)[j.val]!
  exact (List.getElem_of_eq he h).trans (getElem!_pos (r2ThirdReceipt s) j.val h').symm

theorem r2_unit_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 2,vecMul (z t.val) G=axis (thirdAssigned 2 t.val))
    (s j : Fin 27) : vecMul (z (unit2Third s j)) G=axis (r2UnitSlots s) :=
  r2CompactThird.factor_of_full r2_third_check z G hfull s j

/-- Exact literal third factor on the shared raw polynomial variable
family; not a separately chosen quotient for these 27 seats. -/
def r2UnitThirdRow (s j : Fin 27) (l : Fin 118) : MvPolynomial (RawVar 593 118) ℂ :=
  rawPoly (unit2Third s j) l

theorem r2_full_third_with_units (E : Fin 79 ⊕ Fin 39 ≃ Fin 118) :
    ∃ p : RawVar 593 118 → ℂ,
      let G := (polyHead E (markRows (segmentedHead 2))).map (eval p)
      (pivotBlock E ((markRows (b:=118) (segmentedHead 2)).map (eval p))).det=1 ∧
      (∀ t : Exterior roster next 2,
        vecMul (fun j => p (t.val,j)) G=axis (thirdAssigned 2 t.val)) ∧
      ∀ (s j : Fin 27),
        vecMul (fun l => eval p (r2UnitThirdRow s j l)) G=axis (r2UnitSlots s) := by
  obtain ⟨p,hp,hfull⟩ := full_segmented_third 2 E
  let z : ListOf 593 118 := fun i j => p (i,j)
  let G := (polyHead E (markRows (segmentedHead 2))).map (eval p)
  refine ⟨p,hp,hfull,fun s j => ?_⟩
  simp only [r2UnitThirdRow,rawPoly,eval_X]
  exact r2_unit_third_of_full z G hfull s j

#print axioms r2_third_mark_receipt
#print axioms r2_unit_third_of_full
#print axioms r2_full_third_with_units
end
end RectangularH3.SmallWide.Split169
''')
image="".join(part)
arg.literal.write_text(literal)
arg.runs.write_text(image)
arg.audit.write_text(json.dumps(dict(pin=d["commit"],receipt_sha256=sha(raw),
    segmented_sha256=sha(seg),literal_sha256=sha(literal.encode()),lean_sha256=sha(image.encode()),
    counts=dict(counts),ordered_rows=rows),indent=2)+"\n")
print(json.dumps(counts,sort_keys=True))

