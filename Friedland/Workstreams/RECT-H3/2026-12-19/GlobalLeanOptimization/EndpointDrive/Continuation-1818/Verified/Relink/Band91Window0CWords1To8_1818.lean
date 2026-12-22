import Band91Window0AllCData1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem window0_CWords1To8_1818 : ∀ i : Fin 8,
    (∑ k : Fin 35, allWin0ACoeff1818 ⟨1+i.val,by have := i.isLt; omega⟩ k * win0VWord1818 k) =
      pack betaWindow01818 (List.ofFn (allWin0CResidue1818 ⟨1+i.val,by have := i.isLt; omega⟩)) +
      1009 * pack betaWindow01818 (List.ofFn (allWin0CQuotient1818 ⟨1+i.val,by have := i.isLt; omega⟩)) := by
  decide +kernel

#print axioms window0_CWords1To8_1818
end RectangularH3.LowDeficit.BAND
