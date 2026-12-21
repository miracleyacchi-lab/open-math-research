import G29KrylovTemporalDigits
import G29Temporal32At552_01LData
import G29Small01LeftPolyTapes

namespace RectangularH3.Krylov.TemporalCompact01L
open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 2048
local notation "S" => G29Temporal32At552_01L.getState
private abbrev b : ℕ := 2^32
def reverseWeights : ℕ := 0x26d000001460000011d000000e1000003ac00000118000002ea0000035f0000037900000292000002d20000014300000038000002550000019a000001920000007b00000172000002ca0000002e0000011f00000338000003c80000017600000126000000d10000027300000083000002670000015c000000b9000002dc
theorem weight_readback_1248 : ∀ k : Fin 32, digit b reverseWeights (31-k.val) =
    digit (2^40) Small01LeftPolyTapes.packedQ (1041-(552+k.val)) := by
  decide +kernel
theorem weighted_window_integer_1248 :
    (∑ k : Fin 32, digit (2^40) Small01LeftPolyTapes.packedQ (1041-(552+k.val)) *
      digit b (S 0) k.val) = digit b ((S 0 % b^32) * reverseWeights) 31 := by
  decide +kernel

#print axioms weighted_window_integer_1248
#print axioms weight_readback_1248
end
end RectangularH3.Krylov.TemporalCompact01L
