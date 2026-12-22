import StarOddLocalData0338
namespace RectangularH3.StarBlocks0338.OddLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem rows_01 (i : Fin 42) : projCheck (r:=11) row X Y Z W Q ⟨48+i.val,by have := i.isLt;omega⟩=true := by
  revert i
  decide +kernel

#print axioms rows_01
end RectangularH3.StarBlocks0338.OddLocal
