import Band91PairWideData1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem pairWideRead71858 (j : Fin 13) : pack betaArm1818 (List.ofFn (pairNat1818 7 j)) = pairWideWord1858 7 j := by
  revert j
  decide +kernel

#print axioms pairWideRead71858
end RectangularH3.LowDeficit.BAND
