#!/usr/bin/env python3
"""Generate only the 160 unverified historic allocation receipts."""
import csv
from pathlib import Path
import re
import sys

original, dest = (Path(s) for s in sys.argv[1:])
dest.mkdir(parents=True,exist_ok=True)
seen=set()
queue=[]
modules=[]
ns="RectangularH3.EarlyTransport46"
for p in sorted(original.glob("ThirdAllocA*B*.lean")):
    tag=p.stem.removeprefix("ThirdAlloc")
    if tag not in {"A19B1","A20B0","A20B1","A20B2","A21B0","A22B0","A22B1","A22B2","A23B0","A24B0","A24B1","A25B0","A26B0","A27B0","A29B0"}: continue
    a=int(tag[1:].split("B")[0])
    big="allocations"+tag
    source=p.read_text()
    pre,rest=source.split("def "+big,1)
    rows=re.findall(r"^  (\(\d+, .*\))[,\]]?$",rest,re.M)
    cells={(a,int(r[1:r.index(",")])) for r in rows}
    assert len(cells)==len(rows) and not seen & cells, p
    seen |= cells
    small=[]
    size=2 if a < 21 else 1
    pred=f"(fun x => decide (allocReceiptNext {a} x.1 x.2.1 x.2.2))"
    for i in range(0,len(rows),size):
        mod=p.stem+"Residual"+str(i//size)
        defined=big+"Residual"+str(i//size)
        data=",\n  ".join(rows[i:i+size])
        (dest/(mod+".lean")).write_text(pre+f"""def {defined} : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  {data}
]
theorem {defined}_checked :
    {defined}.all {pred} = true := by decide +kernel

#print axioms {defined}_checked
end {ns}
""")
        if a >= 27:
            out = dest/(mod+".lean")
            v = out.read_text().split(f"theorem {defined}_checked",1)[0]
            h = Path("h3-recover-1300/fast/ThirdAllocA29B0Residual0.lean").read_text()
            h = "theorem allocations" + h.split("theorem allocations",1)[1]
            h = h.replace("allocationsA29B0Residual0",defined).replace("allocReceiptNext 29",f"allocReceiptNext {a}")
            v = v.replace("import ThirdNumericAllocationPilotNext\n","import ThirdNumericAllocationPilotNext\nimport Mathlib.Tactic.FinCases\n",1)
            out.write_text(v+h)
        queue.append((mod,f"{ns}.{defined}_checked",",".join(r[1:r.index(",")] for r in rows[i:i+size])))
        small.append((mod,defined))
    imports="\n".join("import "+m for m,_ in small)
    concat=" ++ ".join(d for _,d in small)
    lemmas=", ".join([big,"List.all_append"]+[d+"_checked" for _,d in small]+["Bool.true_and"])
    (dest/p.name).write_text(imports+f"""

namespace {ns}
def {big} : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := {concat}

theorem {big}_checked : {big}.all {pred} = true := by
  simp only [{lemmas}]

theorem {big}_receipt {{b r : ℕ}} {{arr : List (ℕ × ℕ × ℕ)}}
    (h : (b,r,arr) ∈ {big}) : allocReceiptNext {a} b r arr :=
  of_decide_eq_true (List.all_eq_true.mp {big}_checked _ h)

#print axioms {big}_receipt
end {ns}
""")
    queue.append((p.stem,f"{ns}.{big}_receipt","append-only"))
    modules.append((p.stem,a,big))
assert len(seen)==103
(dest/"queue.tsv").write_text("module\tdeclaration\tposition\n"+"".join("\t".join(r)+"\n" for r in queue))
