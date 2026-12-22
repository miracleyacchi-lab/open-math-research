import StarGapTwoLocalData0534
import StarRowRange0450
namespace RectangularH3.StarBlocks0338.GapTwoLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem rows_01 (i : Fin 48) : projCheck (r:=17) row X Y Z W Q ⟨48+i.val,by have := i.isLt;omega⟩=true :=
  projRange_sound (r:=17) row X Y Z W Q (by decide) 48 48 (by decide)
    (by decide +kernel) i

#print axioms rows_01
end RectangularH3.StarBlocks0338.GapTwoLocal
