import Band91PairTargetRhs1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem pair_first9_pack_rhs1818 : ∀ i : Fin 9,
    pack betaPair1818 (List.ofFn (rAllPair1818 ⟨i.val, by have := i.isLt; omega⟩)) =
      pack betaPair1818 (List.ofFn (targetPairNat1818 ⟨i.val, by have := i.isLt; omega⟩)) := by
  decide +kernel
#print axioms pair_first9_pack_rhs1818
end RectangularH3.LowDeficit.BAND
