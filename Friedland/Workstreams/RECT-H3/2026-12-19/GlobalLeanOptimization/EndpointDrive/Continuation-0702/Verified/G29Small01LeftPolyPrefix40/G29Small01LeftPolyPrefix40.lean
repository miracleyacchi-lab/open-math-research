import G29Small01LeftPolyTapes
import G29Temporal01LActual40Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private def windowDigit40 (k : ℕ) : ℕ :=
  if k < 8 then digit (2^32) TemporalCompact01L.momentsPacked k
  else digit (2^32) G29Temporal32At8_01L.momentsPacked (k-8)

private theorem same_first40Digits :
    ∀ k : Fin 40, digit (2^40) packedmoments k.val = windowDigit40 k.val := by decide +kernel

theorem packed_prefix40_physical (k : ℕ) (hk : k < 40) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  rw [← first_forty_actual_joined.2 k hk]
  have h := congrArg (fun z : ℕ => (z : ZMod 1009)) (same_first40Digits ⟨k,hk⟩)
  by_cases h8 : k < 8
  · simpa only [windowDigit40, observed40, observed8, TemporalCompact01L.B, if_pos h8] using h
  · simpa only [windowDigit40, observed40, G29Temporal32At8_01L.observed32, G29Temporal32At8_01L.B, if_neg h8] using h
#print axioms packed_prefix40_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
