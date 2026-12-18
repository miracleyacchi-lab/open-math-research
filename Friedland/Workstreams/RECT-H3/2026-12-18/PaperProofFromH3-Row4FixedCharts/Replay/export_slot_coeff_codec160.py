#!/usr/bin/env python3
"""Make the exact per-owner coefficient-ticket catalogue; never solve a rank."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

p=argparse.ArgumentParser()
p.add_argument("receipt")
p.add_argument("lean_file")
p.add_argument("report")
a=p.parse_args()
blob=Path(a.receipt).read_bytes()
r=json.loads(blob)
assert (r["a"],r["b"],r["c"],r["rank"])==(15,66,118,593)
M=r["owner_counts"]
degs=r["degree"]
starts=[sum(M[:i]) for i in range(15)]
owner=[i for i,n in enumerate(M) for _ in range(n)]
assert len(owner)==593
assert len(r["receivers"])==15
hist=Counter()
rows=[]
for g,data in enumerate(r["receivers"]):
    owner_words=[]
    assert g==data["g"] and len(data["slots"])==data["e"] and data["K"]==66-M[g]
    for sid,slot in enumerate(data["slots"]):
        unit=[[] for _ in M]
        selection=[0 for _ in M]
        for t in slot["tickets"]:
            i=t["owner"]; ev=t["eval"]; off=starts[i]
            assert i==owner[ev] and i not in (g,(g-1)%15)
            unit[i].append(ev-off)
            for u in t["pure"]:
                assert owner[u]==i
                unit[i].append(u-off)
            if t["combination"]:
                co=t["combination"];k,q,_=r["data"][i]
                h=ev-off-k
                assert 0<=h<q<=degs[i] and selection[i]==0
                assert co["dimension"]==degs[i]-h
                assert co["earlier"]==list(range(off+k,off+k+h))
                assert co["core"]==list(range(off,off+k))
                selection[i]=h+1
        for u in slot["completion"]:
            i=owner[u]
            assert i not in (g,(g-1)%15)
            unit[i].append(u-starts[i])
        read=[]
        for i,x in enumerate(unit):
            h=selection[i]
            assert len(set(x))==len(x) and all(0<=j<M[i]<=40 for j in x)
            if h:
                k,q,_=r["data"][i]
                assert min(x)>=k and h<=q and M[(i+1)%15]>=data["K"]
                hist["nested"]+=1
            packed=sum(2**j for j in x)
            word="".join(chr(33+((packed>>(6*j))%64)) for j in range(7))+chr(33+h)
            assert sum((ord(c)-33)*64**j for j,c in enumerate(word[:7]))==packed
            assert ord(word[7])-33==h
            read.append(word)
            hist["unit_rows"]+=len(x)
            hist["tail_rows"]+=(degs[i]-h+1 if h else 0)
            hist["cells_with_rows"]+=bool(x or h)
            hist["cells"]+=1
        actual_rows=sum(map(len,unit))+sum(degs[i]-h+1 for i,h in enumerate(selection) if h)
        assert actual_rows==data["K"]
        owner_words.append("".join(read))
        hist["slots"]+=1
    rows.append(owner_words)
assert hist["slots"]==584
assert hist["unit_rows"]+hist["tail_rows"]==sum(x["e"]*x["K"] for x in r["receivers"])
assert all(s.isascii() for owner_words in rows for s in owner_words)
s="""import SplitRosterPilot158

namespace RectangularH3.SmallWide.Split160.Packed
open RectangularH3.SmallWide.Split158.Pilot

/-- Fixed pilot donor-slot words: seven ASCII base-64 digits for the
ordinary/earlier-unit mask, one for the one-based combination index
(0 means no combination). Each physical sender keeps its own labels. -/
def words : Fin 15 → Array String
"""
for g,row in enumerate(rows):
    s+=f"| ⟨{g},_⟩ => #["+",".join(json.dumps(x) for x in row)+"]\n"
s+="""| _ => #[]

def cell (g : Fin 15) (s : ℕ) (i : Fin 15) : ℕ × ℕ :=
  let a := ((words g)[s]!).toUTF8
  let base := 8*i.val
  let digit := fun t => (a[base+t]!).toNat-33
  (((List.range 7).map (fun t => digit t * 64^t)).sum, digit 7)

def UnitIndex (g : Fin 15) (s : ℕ) (i : Fin 15) :=
  {l : Fin (m i) // (cell g s i).1.testBit l.val = true}

def unit (g : Fin 15) (s : ℕ) (i : Fin 15) : UnitIndex g s i ↪ Fin (m i) :=
  ⟨Subtype.val,Subtype.val_injective⟩

def tail (g : Fin 15) (s : ℕ) (i : Fin 15) : Option (Fin (tails i)) :=
  let n := (cell g s i).2
  if h : 0<n ∧ n≤tails i then some ⟨n-1,by omega⟩ else none

/-- The compressed exact receipt produces the same nested pilot
ticket as the manually traced physical labels. -/
set_option maxRecDepth 12000 in
theorem actual_slot09 :
    cell 0 9 13=(2^15+2^16,2) ∧
    cell 0 9 3=(sumSlot09Completion,0) ∧ cell 0 9 4=(1,0) := by
  decide +kernel

end RectangularH3.SmallWide.Split160.Packed
"""
s=s.replace("sumSlot09Completion",str(sum(2**j for j in range(29,40))))
Path(a.lean_file).write_text(s)
out=dict(pin=r["commit"],receipt=hashlib.sha256(blob).hexdigest(),counts=hist,
         lean_sha256=hashlib.sha256(s.encode()).hexdigest())
Path(a.report).write_text(json.dumps(out,indent=2)+"\n")
print(out)

