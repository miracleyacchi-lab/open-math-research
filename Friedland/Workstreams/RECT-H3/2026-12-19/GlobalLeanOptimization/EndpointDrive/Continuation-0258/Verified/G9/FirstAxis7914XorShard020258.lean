import FirstAxis7914BinaryData0258
namespace RectangularH3.Noncyclic79140258
open Packed5 SparseTangentXor0258
set_option maxRecDepth 4000
set_option maxHeartbeats 0

theorem rows_02 (j : Fin 98) :
    checkRow 7 9 14 32 X Y Z B ⟨196+j.val, by have := j.isLt; omega⟩ = true := by
  revert j
  decide +kernel
#print axioms rows_02
end RectangularH3.Noncyclic79140258
