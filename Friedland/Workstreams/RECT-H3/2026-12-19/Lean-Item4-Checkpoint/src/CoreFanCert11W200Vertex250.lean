import CoreFanCert11W200Prep248
import CoreFanVertexReceipt249

namespace RectangularH3.FortyEight.SmallWide.Certificate11W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private def marksLeft250 : Fin 7 → CorePacked200 :=
  ![⟨0x89, 4⟩, ⟨0xee, 4⟩, ⟨0x284, 4⟩, ⟨0x3b5, 4⟩, ⟨0x2e7, 4⟩, ⟨0x2bf, 4⟩, ⟨0x171, 4⟩]
private def markInv250 (i : Fin 7) : Matrix (Fin 1) (Fin 4) (ZMod 1009) :=
  (marksLeft250 i).matrix
private def widen250 (i : Fin 7) : Fin 12 := ⟨i.val,by have hi := i.isLt; omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem markInv_eq250 :
     ∀ l : Fin 7, markInv250 l * fanSelected249 F (widen250 l) = 1 := by
  intro l
  apply Matrix.ext
  intro i j
  apply ZMod.val_injective
  revert l i j
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem vertex250 :
    Contact.Generic (fanValid234 12 7 1 4 (by decide)) := by
  have hp := preconditions248.1
  have ha := preconditions248.2.1
  refine fan_of_modular_vertex249 (p := 12) (k := 7) (n := 1) (H := 4) (r := 1009)
    (by decide) xtInt ytInt F hp ha ?_
  intro i hi u v eq
  let l : Fin 7 := ⟨i.val,hi⟩
  have hI : widen250 l = i := Fin.ext rfl
  have hm := markInv_eq250 l
  rw [hI] at hm
  have hh := congrArg (markInv250 l).mulVec eq
  simpa only [Matrix.mulVec_mulVec,hm,Matrix.one_mulVec] using hh

#print axioms vertex250
end RectangularH3.FortyEight.SmallWide.Certificate11W200
