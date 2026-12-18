import json
from pathlib import Path
import sys
d=json.loads(Path(sys.argv[1]).read_text())
assert d['format']==[15,66,118,593] and d['prime']==65521 and d['receiver']==d['seat']==0
s='''import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split157
open Matrix
'''
for name,k in [('seatData','matrix'),('inverseData','right_inverse')]:
    a=d[k]
    assert len(a)==27 and all(len(x)==27 for x in a)
    s+=f"\ndef {name} : Array (Array ℕ) := #[\n"+",\n".join("  #"+str(x) for x in a)+"\n]\n"
s+='''

def seatM : Matrix (Fin 27) (Fin 27) (ZMod 65521) :=
  fun i j => ((seatData[i.val]!)[j.val]! : ℕ)

def seatInv : Matrix (Fin 27) (Fin 27) (ZMod 65521) :=
  fun i j => ((inverseData[i.val]!)[j.val]! : ℕ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem seatPilot_inverse : seatM*seatInv=1 := by
  ext i
  suffices H : ∀ j, (seatM*seatInv) i j = (1 : Matrix (Fin 27) (Fin 27) (ZMod 65521)) i j by
    exact H _
  fin_cases i <;> decide +kernel

theorem seatPilot_full : Function.Surjective seatM.mulVec :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨seatInv,seatPilot_inverse⟩

#print axioms seatPilot_inverse
#print axioms seatPilot_full
end RectangularH3.SmallWide.Split157
'''
Path(sys.argv[2]).write_text(s)
