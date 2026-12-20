#!/usr/bin/env python3
"""Emit a Lean row, with its equation to the literal modular pair matrix."""
from pathlib import Path
import sys
trace, out = map(Path,sys.argv[1:3])
k=int(sys.argv[3])
events=trace.open()
assert next(events).strip()=="kernel pairs 0"
tag,mat,m,n,*arr=next(events).split()
assert (tag,mat,m,n)==("mat","input","135","169")
assert len(arr)==135*169 and 0<=k<135 and all(0<=int(x)<1009 for x in arr)
row=", ".join(arr[k*169:(k+1)*169])
out.write_text(f"""import BandActualFront
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairPilotRow{k} : Array Nat := #[{row}]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem literal_pair_pilot_row{k} :
    ∀ p : Fin 13 × Fin 13,
      (pairMatrix pilot1395.coordX pilot1395.coordY) ({k} : Fin 135) p =
        (pairPilotRow{k}.getD (13*p.1.val + p.2.val) 0 : ZMod 1009) := by
  decide +kernel

#print axioms literal_pair_pilot_row{k}
end RectangularH3.LowDeficit.BAND
""")
