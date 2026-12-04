import Mathlib

namespace ResearchVerification

/-- Representatives in one half-open interval of length n are unique. -/
theorem phaseBasisLiftUnique (n l x y : ℤ)
    (hn : 0 < n) (hx : l ≤ x ∧ x < l + n) (hy : l ≤ y ∧ y < l + n)
    (hmod : n ∣ x - y) : x = y := by
  obtain ⟨k, hk⟩ := hmod
  rcases lt_trichotomy k 0 with hneg | hzero | hpos
  · have hk1 : k ≤ -1 := by omega
    have hm : n * k ≤ -n := by
      calc
        n * k ≤ n * (-1) := mul_le_mul_of_nonneg_left hk1 hn.le
        _ = -n := by ring
    omega
  · subst k
    simp at hk
    omega
  · have hk1 : 1 ≤ k := by omega
    have hm : n ≤ n * k := by
      calc
        n = n * 1 := by ring
        _ ≤ n * k := mul_le_mul_of_nonneg_left hk1 hn.le
    omega

/-- Division-free direct basis mass cap. -/
theorem phaseBasisMassCap (n L t M B : ℝ)
    (hlo : n ≤ 2 * t * L)
    (hhi : 4 * t * L ≤ 4 * t * M * B + n) :
    n ≤ 4 * t * M * B := by
  nlinarith only [hlo, hhi]

/-- Division-free anchored basis mass cap. -/
theorem phaseBasisAnchorMassCap (n L t m M B : ℝ)
    (hn : 0 < n) (hm : 0 < m)
    (hlo : n ≤ 2 * t * L)
    (hhi : 4 * t * m * L ≤ 16 * t * n * M * B + n * m) :
    m ≤ 16 * t * M * B := by
  have h₁ := mul_le_mul_of_nonneg_right hlo hm.le
  have h₂ : n * m ≤ 16 * t * n * M * B := by
    nlinarith only [h₁, hhi]
  by_contra! h
  have h₃ := mul_lt_mul_of_pos_left h hn
  nlinarith only [h₂, h₃]

end ResearchVerification

#print axioms ResearchVerification.phaseBasisLiftUnique
#print axioms ResearchVerification.phaseBasisMassCap
#print axioms ResearchVerification.phaseBasisAnchorMassCap
