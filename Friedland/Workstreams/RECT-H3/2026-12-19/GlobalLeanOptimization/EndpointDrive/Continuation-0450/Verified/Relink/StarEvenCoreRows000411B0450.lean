import StarEvenCoreData0411
import StarRowRange0450
namespace RectangularH3.StarBlocks0338.EvenCore
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem rows_00B (i : Fin 24) : projCheck (r:=18) row X Y Z W Q ⟨24+i.val,by have := i.isLt;omega⟩=true :=
  projRange_sound (r:=18) row X Y Z W Q (by decide) 24 24 (by decide)
    (by decide +kernel) i

#print axioms rows_00B
end RectangularH3.StarBlocks0338.EvenCore
