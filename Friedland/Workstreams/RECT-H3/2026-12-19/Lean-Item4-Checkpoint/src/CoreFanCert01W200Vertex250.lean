import CoreFanCert01W200Prep223
import CoreFanVertexReceipt249

namespace RectangularH3.FortyEight.SmallWide.Certificate01W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private def marksLeft250 : Fin 6 → CorePacked200 :=
  ![⟨0x2ba, 3⟩, ⟨0x6a, 3⟩, ⟨0x246, 3⟩, ⟨0x79, 3⟩, ⟨0xc6, 3⟩, ⟨0x75, 3⟩]
private def markInv250 (i : Fin 6) : Matrix (Fin 1) (Fin 3) (ZMod 1009) :=
  (marksLeft250 i).matrix
private def widen250 (i : Fin 6) : Fin 9 := ⟨i.val,by have hi := i.isLt; omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem markInv_eq250 :
     ∀ l : Fin 6, markInv250 l * fanSelected249 F (widen250 l) = 1 := by
  intro l
  apply Matrix.ext
  intro i j
  apply ZMod.val_injective
  revert l i j
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem vertex250 :
    Contact.Generic (fanValid234 9 6 1 3 (by decide)) := by
  have hp := pilotPreconditions.1
  have ha := pilotPreconditions.2.1
  refine fan_of_modular_vertex249 (p := 9) (k := 6) (n := 1) (H := 3) (r := 1009)
    (by decide) xtInt ytInt F hp ha ?_
  intro i hi u v eq
  let l : Fin 6 := ⟨i.val,hi⟩
  have hI : widen250 l = i := Fin.ext rfl
  have hm := markInv_eq250 l
  rw [hI] at hm
  have hh := congrArg (markInv250 l).mulVec eq
  simpa only [Matrix.mulVec_mulVec,hm,Matrix.one_mulVec] using hh

#print axioms vertex250
end RectangularH3.FortyEight.SmallWide.Certificate01W200
