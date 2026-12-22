import StarOddLocalData0338
namespace RectangularH3.StarBlocks0338.OddLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem words_02 (i : Fin 48) : W.at (96+i.val)=pack 8192 90 (entry R (96+i.val)) := by
  revert i
  decide +kernel

#print axioms words_02
end RectangularH3.StarBlocks0338.OddLocal
