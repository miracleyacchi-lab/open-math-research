import Band91PairTargetRhs1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem pair_free_rows1818 :
    (pairNMatrix1818.submatrix (fun f => pairNormIndex1818 (.inr f)) id) = 1 := by
  have h : ∀ f g : Fin 35, pairNMatrix1818 (pairNormIndex1818 (.inr f)) g =
      (if f = g then 1 else 0 : ZMod 1009) := by
    decide +kernel
  ext f g
  simpa only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] using h f g
#print axioms pair_free_rows1818
end RectangularH3.LowDeficit.BAND
