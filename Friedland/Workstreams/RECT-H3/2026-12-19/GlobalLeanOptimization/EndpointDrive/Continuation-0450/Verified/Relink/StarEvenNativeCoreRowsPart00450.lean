import StarLocalRead0411
import StarEvenCoreData0411

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem even_core_row_part0 (i : Fin 120) : EvenCore.rids[0+i.val]! = (⟨0+i.val,by have := i.isLt;omega⟩ : Fin 360) := by
  revert i
  decide +kernel

#print axioms even_core_row_part0
end
end RectangularH3.StarBlocks0338
