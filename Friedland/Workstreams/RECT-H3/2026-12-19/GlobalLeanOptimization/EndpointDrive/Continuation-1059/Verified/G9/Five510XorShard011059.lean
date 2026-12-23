import Five510BinaryData1059
namespace RectangularH3.Five510Physical1059
open Packed5 SparseTangentXor0258
set_option maxRecDepth 4000
set_option maxHeartbeats 0

theorem rows_01 (j : Fin 100) :
    checkRow 5 5 10 14 X Y Z B ⟨100+j.val, by have := j.isLt; omega⟩ = true := by
  revert j
  decide +kernel
#print axioms rows_01
end RectangularH3.Five510Physical1059
