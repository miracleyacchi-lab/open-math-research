import Five1014BinaryData0812
namespace RectangularH3.Five1014Physical0812
open Packed5 SparseTangentXor0258
set_option maxRecDepth 4000
set_option maxHeartbeats 0

theorem rows_02 (j : Fin 100) :
    checkRow 5 10 14 26 X Y Z B ⟨200+j.val, by have := j.isLt; omega⟩ = true := by
  revert j
  decide +kernel
#print axioms rows_02
end RectangularH3.Five1014Physical0812
