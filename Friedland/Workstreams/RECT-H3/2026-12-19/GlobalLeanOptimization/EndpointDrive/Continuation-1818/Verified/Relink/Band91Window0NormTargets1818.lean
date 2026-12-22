import Band91Window0NormData1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem window0_pivotRhs1818 : ∀ (i : Fin 24) (j : Fin 24),
    (rWindow01818 i (window0NormIndex1818 (.inl j)) : ZMod 1009) =
      (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) i j := by
  have h : ∀ (i j : Fin 24),
      (rWindow01818 i (window0NormIndex1818 (.inl j)) : ZMod 1009) =
        (if i = j then 1 else 0 : ZMod 1009) := by
    decide +kernel
  intro i j
  simpa only [Matrix.one_apply] using h i j



set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem window0_freeRhs1818 : ∀ (i : Fin 24) (j : Fin 9),
    (rWindow01818 i (window0NormIndex1818 (.inr j)) : ZMod 1009) =
      -bWindow01818 (window0NormIndex1818 (.inl i)) j := by
  decide +kernel

theorem window0_freeRows1818 :
    (bWindow01818.submatrix (fun f => window0NormIndex1818 (.inr f)) id) = 1 := by
  have h : ∀ f g : Fin 9, bWindow01818 (window0NormIndex1818 (.inr f)) g =
      (if f = g then 1 else 0 : ZMod 1009) := by
    decide +kernel
  ext f g
  simpa only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] using h f g



#print axioms window0_pivotRhs1818
#print axioms window0_freeRhs1818
#print axioms window0_freeRows1818
end RectangularH3.LowDeficit.BAND
