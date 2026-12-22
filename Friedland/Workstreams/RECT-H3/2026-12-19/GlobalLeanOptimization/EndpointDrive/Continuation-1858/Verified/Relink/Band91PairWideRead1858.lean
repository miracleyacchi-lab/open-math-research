import Band91PairWideRead01858
import Band91PairWideRead11858
import Band91PairWideRead21858
import Band91PairWideRead31858
import Band91PairWideRead41858
import Band91PairWideRead51858
import Band91PairWideRead61858
import Band91PairWideRead71858
import Band91PairWideRead81858
import Band91PairWideRead91858
import Band91PairWideRead101858
import Band91PairWideRead111858
import Band91PairWideRead121858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix
theorem pairWideRead1858 (i j : Fin 13) : pack betaArm1818 (List.ofFn (pairNat1818 i j)) = pairWideWord1858 i j := by
  fin_cases i
  · exact pairWideRead01858 j
  · exact pairWideRead11858 j
  · exact pairWideRead21858 j
  · exact pairWideRead31858 j
  · exact pairWideRead41858 j
  · exact pairWideRead51858 j
  · exact pairWideRead61858 j
  · exact pairWideRead71858 j
  · exact pairWideRead81858 j
  · exact pairWideRead91858 j
  · exact pairWideRead101858 j
  · exact pairWideRead111858 j
  · exact pairWideRead121858 j

#print axioms pairWideRead1858
end RectangularH3.LowDeficit.BAND
