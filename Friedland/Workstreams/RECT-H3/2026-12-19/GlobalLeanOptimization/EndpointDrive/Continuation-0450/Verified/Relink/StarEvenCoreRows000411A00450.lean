import StarEvenCoreData0411
import StarRowRange0450
namespace RectangularH3.StarBlocks0338.EvenCore
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem rows_00A0 (i : Fin 12) : projCheck (r:=18) row X Y Z W Q ⟨0+i.val,by have := i.isLt;omega⟩=true := by
  exact projRange_sound (r:=18) row X Y Z W Q (by decide) 0 12 (by decide)
    (by decide +kernel) i

#print axioms rows_00A0
end RectangularH3.StarBlocks0338.EvenCore
