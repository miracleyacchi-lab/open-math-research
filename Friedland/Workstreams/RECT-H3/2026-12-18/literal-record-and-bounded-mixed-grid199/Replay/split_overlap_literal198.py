#!/usr/bin/env python3
"""Emit bounded literal-matrix comparison leaves for a fixed packed chart."""
import re
from pathlib import Path
import argparse
def write_changed(path, content):
    if not path.is_file() or path.read_text() != content:
        path.write_text(content)

p=argparse.ArgumentParser()
p.add_argument("directory",type=Path)
p.add_argument("module")
p.add_argument("--step",type=int,default=4)
x=p.parse_args()
d=x.directory
stem=x.module
step=x.step
assert step>0
src=(d/(stem+".lean")).read_text()
pre,rest=src.split("set_option",1)
pre=re.sub(r'(?m)^import (PairedBind\w+(?:Succ[12]|Donor[12]))$',
           lambda m: 'import '+m.group(1)+'Bound198',pre)

head=re.search(r'^namespace (.+)$',pre,re.M).group(1)
assert len(re.findall(r'^namespace ',pre,re.M))==1
chart=re.search(r'^import (OverlapChart\w+)$',pre,re.M).group(1)
raw=(d/(chart+"Data.lean")).read_text()
cols={k:int(n) for k,n in re.findall(r'^def (\w+) : PackedOverlap196 := ⟨0x\w+,(\d+)⟩$',raw,re.M)}
assert set(cols)=={"pivot","upper","rest","inv"}, cols
m,k=cols["pivot"],cols["rest"]
assert cols["inv"]==m and cols["upper"]==k
n=(m+step-1)//step
base=stem+"Raw198"
write_changed(d/(base+".lean"), pre.rstrip()+f"\n\nend\nend {head}\n")
leaves=[]
def prop(kind, j):
    mat=f"pivot{kind.capitalize()} source frame i {j}"
    packed=f"{chart}.{dict(left='pivot',right='rest')[kind]}"
    return f"ZMod.val ({mat}) = {packed}.digit i.val {j}.val % 65521"
for z in range(n):
    leaf=stem+f"Read198Block{z}"
    leaves.append(leaf)
    end=f"end {head}\n"
    code=f"import {base}\n\nnamespace {head}\nopen Matrix RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.Split188 RectangularH3.SmallWide.RepChart153 RectangularH3.SmallWide.Split158\n\n"
    for kind, width in (("left",m),("right",k)):
        code+=f"""set_option maxRecDepth 2048 in
set_option maxHeartbeats 5000000 in
theorem literal_{kind}_{z} : ∀ i : Fin {m}, i.val/{step}={z} →
    ∀ j : Fin {width}, {prop(kind,'j')} := by
  decide +kernel

#print axioms literal_{kind}_{z}
"""
    write_changed(d/(leaf+".lean"), code+end)
code=''.join(f'import {leaf}\n' for leaf in leaves)+'\n'+pre[pre.index("namespace "):]
for kind,width,field in (("left",m,"pivot"),("right",k,"rest")):
    code+=f"""theorem {kind}198 : pivot{kind.capitalize()} source frame = {chart}.{field}.matrix := by
  ext i j
  have h : i.val/{step} < {n} := by have hh : i.val < {m} := i.isLt; omega
  have all (t : Fin {n}) : ∀ i : Fin {m}, i.val/{step}=t.val → ∀ j : Fin {width},
      {prop(kind,'j')} := by
    fin_cases t
"""
    code+=''.join(f"    · exact literal_{kind}_{z}\n" for z in range(n))
    code+=f"""  have hh := all ⟨i.val/{step},h⟩ i rfl j
  apply ZMod.val_injective 65521
  change ZMod.val (pivot{kind.capitalize()} source frame i j) =
    ZMod.val ({chart}.{field}.digit i.val j.val : ZMod 65521)
  rw [ZMod.val_natCast]
  exact hh

"""
# Avoid re-declaring wrapper abbreviations. Consumers may replace
# the original wrapper import with this file only after its replay passes.
code=code.replace(pre[pre.index("noncomputable section"):], "noncomputable section\n")
code+=f"""
noncomputable def chart : CheckedNormalizedChart194 source frame :=
  {chart}.bound source frame left198 right198

#print axioms chart
end
end {head}
"""
write_changed(d/(stem+"Bound198.lean"), code)
print(base, *leaves, stem+"Bound198")
