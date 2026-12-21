import G29InitialAndVector1226
import G29Small01PadeConsumption0925
import G29Small01LeftPolyPrefix520

namespace RectangularH3.Krylov.Small01LeftPolyTapes

open Polynomial Finset RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
open scoped BigOperators
noncomputable section
set_option maxRecDepth 12000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private abbrev tape (i : ℕ) : ZMod 1009 := digit (2^40) packedmoments i
private abbrev Q := FieldTape packedQ 1042
private abbrev P := FieldTape packedP 1041

/-- Actual consumer of the 520 certified physical observations and existing
Padé/Bézout receipts. The remaining observation and vector inputs are explicit. -/
theorem exact_left_det_ne_zero_of_vector_1226
    (tail : ∀ i : ℕ, 520 ≤ i → i < 1041 →
      tape i = moments exactScaled actualObserver actualInitial i)
    (vector :
      (∑ k ∈ range 1042, Q.coeff k • exactScaled^(1041-k)).mulVec actualInitial = 0) :
    exactScaled.det ≠ 0 := by
  refine det_ne_zero_of_initial_moments_and_vector1226 (n := 1041)
    exactScaled actualObserver actualInitial tape P Q
    (FieldTape packedU 1040) (FieldTape packedV 1041) ?_ vector
    left_poly_degrees_0925.1 left_poly_degrees_0925.2 ?_ left_bezout_modular_0925
  · intro i hi
    by_cases h : i < 520
    · exact packed_prefix520_physical i h
    · exact tail i (by omega) hi
  · rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    have hiFull : i < 2082 := by omega
    have hh := (Polynomial.X_pow_dvd_iff.mp left_pade_modular_0925) i hiFull
    rw [fieldTape_eq_trunc _ 2082, coeff_sub, sub_eq_zero] at hh
    rw [coeff_sub, sub_eq_zero, ← hh, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hk
    simp only [trunc_coeff, if_pos (show k.2 < 1041 by omega),
      if_pos (show k.2 < 2082 by omega)]

#print axioms exact_left_det_ne_zero_of_vector_1226
end
end RectangularH3.Krylov.Small01LeftPolyTapes
