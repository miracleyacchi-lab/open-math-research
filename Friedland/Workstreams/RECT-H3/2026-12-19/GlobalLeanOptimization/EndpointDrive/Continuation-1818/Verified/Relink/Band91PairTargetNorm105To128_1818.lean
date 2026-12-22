import Band91PairTargetRhs1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem pair_target_norm105to128_1818 : ∀ i : Fin 24,
    (∑ k : Fin 134, lAllPair1818 ⟨105+i.val, by have := i.isLt; omega⟩ k * pairLiteralWord1818 k) =
      pack betaPair1818 (List.ofFn (targetPairNat1818 ⟨105+i.val, by have := i.isLt; omega⟩)) +
      1009 * pack betaPair1818 (List.ofFn (qAllPair1818 ⟨105+i.val, by have := i.isLt; omega⟩)) := by
  decide +kernel
#print axioms pair_target_norm105to128_1818
end RectangularH3.LowDeficit.BAND
