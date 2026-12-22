import StarGapEvenLocalData0615
import StarRowRange0450
namespace RectangularH3.StarBlocks0338.GapEvenLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem rows_03 (i : Fin 32) : projCheck (r:=29) row X Y Z W Q ⟨96+i.val,by have := i.isLt;omega⟩=true :=
  projRange_sound (r:=29) row X Y Z W Q (by decide) 96 32 (by decide)
    (by decide +kernel) i

#print axioms rows_03
end RectangularH3.StarBlocks0338.GapEvenLocal
