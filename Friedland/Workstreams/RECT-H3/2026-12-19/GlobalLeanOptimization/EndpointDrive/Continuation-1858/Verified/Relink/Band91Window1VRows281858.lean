import Band91Window1VBase1858
import BandW1Physical1858Data1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W1VRows281858 : ∀ (i : Fin 7) (j : Fin 31),
    (BandW1Physical1858B ⟨28+i.val,by have := i.isLt;omega⟩ j : ZMod 1009) = band91W1V1858 ⟨28+i.val,by have := i.isLt;omega⟩ j := by
  have h : ∀ (i : Fin 7) (j : Fin 31),
      ((BandW1Physical1858B ⟨28+i.val,by have := i.isLt;omega⟩ j : ZMod 1009)).val = (band91W1V1858 ⟨28+i.val,by have := i.isLt;omega⟩ j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)


#print axioms band91W1VRows281858
end RectangularH3.LowDeficit.BAND
