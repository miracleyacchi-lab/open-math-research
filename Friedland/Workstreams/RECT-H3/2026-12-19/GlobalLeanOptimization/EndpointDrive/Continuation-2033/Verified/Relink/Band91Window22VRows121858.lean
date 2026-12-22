import Band91Window22VBase1858
import BandW22Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W22VRows121858 : ∀ (i : Fin 12) (j : Fin 33),
    (BandW22Physical1858B ⟨12+i.val,by have := i.isLt;omega⟩ j : ZMod 1009) = band91W22V1858 ⟨12+i.val,by have := i.isLt;omega⟩ j := by
  have h : ∀ (i : Fin 12) (j : Fin 33), ((BandW22Physical1858B ⟨12+i.val,by have := i.isLt;omega⟩ j : ZMod 1009)).val = (band91W22V1858 ⟨12+i.val,by have := i.isLt;omega⟩ j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)

#print axioms band91W22VRows121858
end RectangularH3.LowDeficit.BAND
