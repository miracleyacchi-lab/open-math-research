import StarEvenLocalData0411
import StarRowRange0450
namespace RectangularH3.StarBlocks0338.EvenLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem rows_03 (i : Fin 46) : projCheck (r:=23) row X Y Z W Q ⟨144+i.val,by have := i.isLt;omega⟩=true :=
  projRange_sound (r:=23) row X Y Z W Q (by decide) 144 46 (by decide)
    (by decide +kernel) i

#print axioms rows_03
end RectangularH3.StarBlocks0338.EvenLocal
