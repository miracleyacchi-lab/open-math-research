import Band91PairLiteralWords1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem pair_literal_eq104to127_1818 : ∀ k : Fin 24,
    pairWord1818 ⟨104+k.val, by have := k.isLt; omega⟩ = pairLiteralWord1818 ⟨104+k.val, by have := k.isLt; omega⟩ := by
  decide +kernel
#print axioms pair_literal_eq104to127_1818
end RectangularH3.LowDeficit.BAND
