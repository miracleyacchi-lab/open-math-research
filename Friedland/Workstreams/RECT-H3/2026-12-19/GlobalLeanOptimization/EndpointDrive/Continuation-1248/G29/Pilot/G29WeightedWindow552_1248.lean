import G29PhysicalStates552_1248
import G29WeightedWindowArithmetic552_1248

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 2048
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
local notation "S" => G29Temporal32At552_01L.getState
private abbrev b : ℕ := 2^32
theorem weighted_window_physical_1248 :
    (∑ k : Fin 32, (digit (2^40) Small01LeftPolyTapes.packedQ (1041-(552+k.val)) : ZMod 1009) *
      (exactScaled^(552+k.val)).mulVec actualInitial (0 : Fin remain)) =
        (digit b ((S 0 % b^32) * reverseWeights) 31 : ZMod 1009) := by
  have h := congrArg (fun x : ℕ => (x : ZMod 1009)) weighted_window_integer_1248
  push_cast at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  have he := congrFun (physical_states552_1248 k.val (Nat.le_of_lt k.isLt)) (0 : Fin remain)
  rw [← he]
  rfl

#print axioms weighted_window_physical_1248
end
end RectangularH3.Krylov.TemporalCompact01L
