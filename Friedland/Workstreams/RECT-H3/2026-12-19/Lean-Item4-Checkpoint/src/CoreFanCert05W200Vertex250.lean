import CoreFanCert05W200Prep248
import CoreFanVertexReceipt249

namespace RectangularH3.FortyEight.SmallWide.Certificate05W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private def marksLeft250 : Fin 6 → CorePacked200 :=
  ![⟨0x2a98b40000000000006c9ad, 7⟩, ⟨0x232f94000000000000ab456, 7⟩, ⟨0x29eb8000000000000f7d11, 7⟩, ⟨0x386db80000000000009d965, 7⟩, ⟨0x1f89f80000000000005a324, 7⟩, ⟨0x36a00400000000000056800, 7⟩]
private def markInv250 (i : Fin 6) : Matrix (Fin 2) (Fin 7) (ZMod 1009) :=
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
    Contact.Generic (fanValid234 9 6 2 7 (by decide)) := by
  have hp := preconditions248.1
  have ha := preconditions248.2.1
  refine fan_of_modular_vertex249 (p := 9) (k := 6) (n := 2) (H := 7) (r := 1009)
    (by decide) xtInt ytInt F hp ha ?_
  intro i hi u v eq
  let l : Fin 6 := ⟨i.val,hi⟩
  have hI : widen250 l = i := Fin.ext rfl
  have hm := markInv_eq250 l
  rw [hI] at hm
  have hh := congrArg (markInv250 l).mulVec eq
  simpa only [Matrix.mulVec_mulVec,hm,Matrix.one_mulVec] using hh

#print axioms vertex250
end RectangularH3.FortyEight.SmallWide.Certificate05W200
