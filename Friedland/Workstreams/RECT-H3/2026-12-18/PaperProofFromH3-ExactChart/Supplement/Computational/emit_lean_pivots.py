#!/usr/bin/env python3
"""Emit just the finite row operations, not repeated dense matrices."""
import json, sys
from pathlib import Path
d=json.loads(Path(sys.argv[1]).read_text())
out=Path(sys.argv[2])
assert (d['a'],d['b'],d['c'],d['r'],d['field'])==(13,22,181,242,1009)
def table(z, rows, cols):
    assert len(z['rows'])==len(z['columns'])==len(z['inverses'])
    a=list(zip(z['rows'],z['columns'],z['inverses']))
    assert all(0<=i<rows and 0<=j<cols and 0<v<1009 for i,j,v in a)
    return "#["+",".join("(%d,%d,%d)"%q for q in a)+"]"
slices=list(d["slices"]); blocks=list(d["blocks"])
assert len(slices)==181 and len(blocks)==61
txt='''import SecondPackedReplay143
import Mathlib.Data.ZMod.Basic

namespace RectangularH3.Second
abbrev RawStep181 := Nat × Nat × Nat

/-- Compact arrays from the recorded elimination operations, not copies of
any of the large radial, slice, or contraction matrices. -/
'''
txt+="def radialSteps181 : Array RawStep181 := "+table(d['radial'],242,286)+"\n"
txt+="def sliceSteps181 : Array (Array RawStep181) := #[\n  "+",\n  ".join(table(z,35,44) for z in slices)+"\n]\n"
txt+="def blockSteps181 : Array (Array RawStep181) := #[\n  "+",\n  ".join(table(z,35,33 if i<60 else 11) for i,z in enumerate(blocks))+"\n]\n"
txt+='''def typedSteps181 {m n : ℕ} (raw : Array RawStep181) :
    List (Fin m × Fin n × ZMod 1009) :=
  raw.toList.filterMap fun (i,j,v) =>
    if hi : i < m then
      if hj : j < n then some (⟨i,hi⟩,⟨j,hj⟩,v)
      else none
    else none

/-- Sized decoding never silently increases the finite certificate.
Before applying a rank theorem its exact row/column pattern must be checked. -/
theorem typedSteps_length181 {m n : ℕ} (raw : Array RawStep181) :
    (typedSteps181 (m:=m) (n:=n) raw).length ≤ raw.size := by
  simpa [typedSteps181] using
    (List.length_filterMap_le (l := raw.toList) (f := fun (x : RawStep181) =>
      if hi : x.1 < m then
        if hj : x.2.1 < n then some ((⟨x.1,hi⟩ : Fin m),(⟨x.2.1,hj⟩ : Fin n),(x.2.2 : ZMod 1009))
        else none
      else none))
#print axioms typedSteps_length181
end RectangularH3.Second
'''
out.write_text(txt)
