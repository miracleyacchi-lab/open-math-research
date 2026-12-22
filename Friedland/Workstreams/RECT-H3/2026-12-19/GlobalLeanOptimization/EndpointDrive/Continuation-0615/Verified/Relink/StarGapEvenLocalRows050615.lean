import StarGapEvenLocalData0615
import StarRowRange0450
namespace RectangularH3.StarBlocks0338.GapEvenLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem rows_05 (i : Fin 32) : projCheck (r:=29) row X Y Z W Q ⟨160+i.val,by have := i.isLt;omega⟩=true :=
  projRange_sound (r:=29) row X Y Z W Q (by decide) 160 32 (by decide)
    (by decide +kernel) i

#print axioms rows_05
end RectangularH3.StarBlocks0338.GapEvenLocal
