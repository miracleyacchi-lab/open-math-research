#!/usr/bin/env python3
"""Generate only the 160 unverified historic allocation receipts."""
import csv
from pathlib import Path
import re
import sys

original, dest = (Path(s) for s in sys.argv[1:])
with (original/"residual160.tsv").open() as f:
    residual = {(int(r["a"]),int(r["b"])) for r in csv.DictReader(f,delimiter="\t")}
assert len(residual) == 160
dest.mkdir(parents=True,exist_ok=True)
seen=set()
queue=[]
modules=[]
ns="RectangularH3.EarlyTransport46"
for p in sorted(original.glob("ThirdAllocA*B*.lean")):
    tag=p.stem.removeprefix("ThirdAlloc")
    a=int(tag[1:].split("B")[0])
    big="allocations"+tag
    source=p.read_text()
    pre,rest=source.split("def "+big,1)
    rows=re.findall(r"^  (\(\d+, .*\))[,\]]?$",rest,re.M)
    cells={(a,int(r[1:r.index(",")])) for r in rows}
    if not cells & residual: continue
    assert cells <= residual and len(cells)==len(rows) and not seen & cells, p
    seen |= cells
    small=[]
    size=4 if a < 21 else 2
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
assert seen==residual,(len(seen),residual-seen)
(dest/"queue.tsv").write_text("module\tdeclaration\tposition\n"+"".join("\t".join(r)+"\n" for r in queue))
imports="\n".join("import "+m for m,_,_ in modules)
packs=",\n".join(f"  ⟨{a}, {d}, by decide, fun x hx => {d}_receipt hx⟩" for _,a,d in modules)
(dest/"ThirdFiniteAllocationGridResidualNext.lean").write_text(f"""import ThirdFiniteAllocationGridLatestNext
{imports}

namespace {ns}

def thirdAllocationPacksResidualNext : List ThirdVerifiedAllocationPack := [
{packs}
]

theorem third_finite_grid_residual_next {{a b : ℕ}}
    (h : ∃ p ∈ thirdAllocationPacksResidualNext, p.hit a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  obtain ⟨p, _, hp⟩ := h
  exact p.grid hp

#print axioms third_finite_grid_residual_next
end {ns}
""")
print(f"{len(seen)} forms; {len(modules)} wrappers; {len(queue)-len(modules)} Leaf batches")
