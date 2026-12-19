import CoreFanCert15W200Prep248
import CoreFanVertexReceipt249

namespace RectangularH3.FortyEight.SmallWide.Certificate15W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private def marksLeft250 : Fin 7 → CorePacked200 :=
  ![⟨0x22dae0000000000000000008b6b5, 9⟩, ⟨0x170830000000000000000009627e, 9⟩, ⟨0x3aace400000000000000000915c1, 9⟩, ⟨0x1d36a8000000000000000000f933, 9⟩, ⟨0x2baadc000000000000000007ba95, 9⟩, ⟨0x3b6bf8000000000000000001869a, 9⟩, ⟨0x32319400000000000000000796c5, 9⟩]
private def markInv250 (i : Fin 7) : Matrix (Fin 2) (Fin 9) (ZMod 1009) :=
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
    Contact.Generic (fanValid234 12 7 2 9 (by decide)) := by
  have hp := preconditions248.1
  have ha := preconditions248.2.1
  refine fan_of_modular_vertex249 (p := 12) (k := 7) (n := 2) (H := 9) (r := 1009)
    (by decide) xtInt ytInt F hp ha ?_
  intro i hi u v eq
  let l : Fin 7 := ⟨i.val,hi⟩
  have hI : widen250 l = i := Fin.ext rfl
  have hm := markInv_eq250 l
  rw [hI] at hm
  have hh := congrArg (markInv250 l).mulVec eq
  simpa only [Matrix.mulVec_mulVec,hm,Matrix.one_mulVec] using hh

#print axioms vertex250
end RectangularH3.FortyEight.SmallWide.Certificate15W200
