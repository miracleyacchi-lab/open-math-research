import Band91Window23VBase1858
import BandW23Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W23VRows121858 : ∀ (i : Fin 12) (j : Fin 31),
    (BandW23Physical1858B ⟨12+i.val,by have := i.isLt;omega⟩ j : ZMod 1009) = band91W23V1858 ⟨12+i.val,by have := i.isLt;omega⟩ j := by
  have h : ∀ (i : Fin 12) (j : Fin 31), ((BandW23Physical1858B ⟨12+i.val,by have := i.isLt;omega⟩ j : ZMod 1009)).val = (band91W23V1858 ⟨12+i.val,by have := i.isLt;omega⟩ j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)

#print axioms band91W23VRows121858
end RectangularH3.LowDeficit.BAND
