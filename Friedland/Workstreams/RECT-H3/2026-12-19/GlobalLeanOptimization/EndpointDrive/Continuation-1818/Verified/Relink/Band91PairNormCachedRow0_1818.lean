import Band91PairNormQuotients1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem pair_norm_cached_row0_1818 :
    (∑ k : Fin 134, lAllPair1818 0 k * pairLiteralWord1818 k) =
      pack betaPair1818 (List.ofFn (rAllPair1818 0)) +
      1009 * pack betaPair1818 (List.ofFn (qAllPair1818 0)) := by
  decide +kernel

#print axioms pair_norm_cached_row0_1818
end RectangularH3.LowDeficit.BAND
