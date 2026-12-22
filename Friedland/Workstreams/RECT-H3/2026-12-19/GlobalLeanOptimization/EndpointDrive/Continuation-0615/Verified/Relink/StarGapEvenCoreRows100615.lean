import StarGapEvenCoreData0615
import StarRowRange0450
namespace RectangularH3.StarBlocks0338.GapEvenCore
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem rows_10 (i : Fin 32) : projCheck (r:=24) row X Y Z W Q ⟨320+i.val,by have := i.isLt;omega⟩=true :=
  projRange_sound (r:=24) row X Y Z W Q (by decide) 320 32 (by decide)
    (by decide +kernel) i

#print axioms rows_10
end RectangularH3.StarBlocks0338.GapEvenCore
