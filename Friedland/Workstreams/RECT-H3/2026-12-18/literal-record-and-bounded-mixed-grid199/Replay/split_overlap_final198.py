#!/usr/bin/env python3
"""Split normalized seat readback into bounded, independent kernel leaves."""
from pathlib import Path
import argparse,re
def write_changed(path, content):
    if not path.is_file() or path.read_text() != content:
        path.write_text(content)

p=argparse.ArgumentParser()
p.add_argument("directory",type=Path)
p.add_argument("module")
p.add_argument("--width",type=int,required=True)
p.add_argument("--step",type=int,default=3)
x=p.parse_args()
d,stem,n,k=x.directory,x.module,x.width,x.step
assert n>=1 and k>=1
src=(d/(stem+"Rank.lean")).read_text()
raw=src.split("set_option",1)[0]
for part in ("Receiver","Succ1","Donor1","Tail1","Succ2","Donor2","Tail2"):
    raw=raw.replace("import "+stem+part+"\n","import "+stem+part+"Bound198\n")
head=re.search(r'^namespace (.+)$',raw,re.M).group(1)
numeric=re.search(r'^import (OverlapNumeric.+)$',raw,re.M).group(1)
base=stem+"FinalRaw198"
frame=re.search(r"normalizedSeat raw (.+?) := by",src,re.S).group(1).strip()
old_call=re.search(r'^theorem exactRank.*?(?=^#print)',src,re.S|re.M).group(0)
write_changed(d/(base+".lean"), raw+f"end\nend {head}\n")
leaves=[]
def expr():
    return (f"ZMod.val (matrixOf {numeric}.normalizedMatrix i j) = "
            f"ZMod.val (normalizedSeat raw {frame} i j)")
for z in range((n+k-1)//k):
    leaf=stem+f"FinalRead198Block{z}"
    leaves.append(leaf)
    code=f"""import {base}
namespace {head}
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.RepChart153 RectangularH3.SmallWide.Split188
local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩
set_option maxRecDepth 2048 in
set_option maxHeartbeats 5000000 in
theorem literal_final_{z} : ∀ i : Fin {n}, i.val/{k}={z} → ∀ j : Fin {n},
    {expr()} := by
  decide +kernel
#print axioms literal_final_{z}
end {head}
"""
    write_changed(d/(leaf+".lean"), code)
code="".join("import "+m+"\n" for m in leaves)+f"""
namespace {head}
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.RepChart153 RectangularH3.SmallWide.Split188
open RectangularH3.SmallWide.Paired186
noncomputable section
local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

theorem finalReadback : matrixOf {numeric}.normalizedMatrix =
    normalizedSeat raw {frame} := by
  ext i j
  apply ZMod.val_injective 65521
  have h : i.val/{k} < {len(leaves)} := by have hi : i.val<{n} := i.isLt; omega
  have all (t : Fin {len(leaves)}) : ∀ i : Fin {n}, i.val/{k}=t.val → ∀ j : Fin {n},
      {expr()} := by
    fin_cases t
"""
code+="".join(f"    · exact literal_final_{z}\n" for z in range(len(leaves)))
code+=f"  exact all ⟨i.val/{k},h⟩ i rfl j\n\n{old_call}#print axioms exactRank\nend\nend {head}\n"
write_changed(d/(stem+"Rank198.lean"), code)
print(base,*leaves,stem+"Rank198")
