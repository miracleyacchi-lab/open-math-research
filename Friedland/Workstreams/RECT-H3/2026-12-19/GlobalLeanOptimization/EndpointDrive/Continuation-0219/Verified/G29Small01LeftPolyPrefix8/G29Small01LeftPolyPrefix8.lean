import G29Small01LeftPolyTapes
import G29Temporal01LActual8Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_first8Digits :
    ∀ k : Fin 8, digit (2^40) packedmoments k.val =
      digit (2^32) TemporalCompact01L.momentsPacked k.val := by decide +kernel

/-- The actual paper residue agrees with the determinant certificate's first eight coefficients. -/
theorem packed_prefix8_physical (k : ℕ) (hk : k < 8) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  rw [← first_eight_actual_joined.2 k hk]
  exact congrArg (fun z : ℕ => (z : ZMod 1009)) (same_first8Digits ⟨k,hk⟩)
#print axioms packed_prefix8_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
