import BandW1Physical1858Data1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW1Physical1858Part16Eq : ∀ i : Fin 8,
    (∑ t : Fin 35, BandW1Physical1858A ⟨16+i.val,by have := i.isLt; omega⟩ t * BandW1Physical1858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW1Physical1858R ⟨16+i.val,by have := i.isLt; omega⟩)) + 1009 * pack 67108864 (List.ofFn (BandW1Physical1858Q ⟨16+i.val,by have := i.isLt; omega⟩)) := by
  decide +kernel

#print axioms BandW1Physical1858Part16Eq
end RectangularH3.LowDeficit.BAND
