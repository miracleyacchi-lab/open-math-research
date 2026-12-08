import Mathlib

namespace ResearchVerification.Friedland

/-- The projective configuration cap for a two-dimensional quotient. -/
theorem pencil_projective_gap (p q : ℤ) :
    p * q - (q + 2 * p - 2) = (p - 1) * (q - 2) := by
  ring

/-- Exact arithmetic criterion for the projective cap not obstructing dominance. -/
theorem pencil_projective_budget_iff (p q : ℤ) (hp : 1 ≤ p) :
    p * q ≤ q + 2 * p - 2 ↔ p = 1 ∨ q ≤ 2 := by
  have he := pencil_projective_gap p q
  constructor
  · intro h
    by_contra hn
    have hpne : p ≠ 1 := fun heq => hn (Or.inl heq)
    have hqgt : ¬ q ≤ 2 := fun hle => hn (Or.inr hle)
    have hpos : 0 < (p - 1) * (q - 2) :=
      mul_pos (by omega) (by omega)
    omega
  · rintro (rfl | hq)
    · omega
    · have hnon : (p - 1) * (q - 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega

/-- Projective-frame parameter count, in signed arithmetic. -/
theorem quotient_frame_budget (d q w : ℤ) :
    (d * w - q + 1) * (w - 1) - (w * w - 1) =
      (d * w - q - w) * (w - 1) := by
  ring

end ResearchVerification.Friedland
