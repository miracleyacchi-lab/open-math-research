import StarOddCoreData0338
namespace RectangularH3.StarBlocks0338.OddCore
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem words_01 (i : Fin 24) : W.at (48+i.val)=pack 8192 60 (entry R (48+i.val)) := by
  revert i
  decide +kernel

#print axioms words_01
end RectangularH3.StarBlocks0338.OddCore
