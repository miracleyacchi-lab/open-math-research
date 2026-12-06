import Mathlib

namespace ResearchVerification.Friedland.GrassmannProjectionCap

/-- The arithmetic rearrangement of the Grassmannian dimension comparison. -/
theorem rearrange (t s h v K : ℤ)
    (H : t * (s - t) ≤ t * (h - t) - v * K) :
    v * K ≤ t * (h - s) := by
  nlinarith only [H]

/-- Necessary inequalities get weaker when either projection lower bound drops. -/
theorem monotone (t s₁ s₂ h v B e p₁ p₂ : ℕ)
    (hs : s₁ ≤ s₂) (hp : p₁ ≤ p₂)
    (H : v * (B + p₂ - e) ≤ t * (h - s₂)) :
    v * (B + p₁ - e) ≤ t * (h - s₁) := by
  exact (Nat.mul_le_mul_left v (Nat.sub_le_sub_right (Nat.add_le_add_left hp B) e)).trans
    (H.trans (Nat.mul_le_mul_left t (Nat.sub_le_sub_left hs h)))

/-- A positive projection is impossible if the receiver bound uses all h directions. -/
theorem excludes_positive (h s v K : ℕ) (hs : 0 < s) (hsh : s ≤ h)
    (H : h ≤ v * K) : ¬ v * K ≤ h - s := by
  omega

#print axioms rearrange
#print axioms monotone
#print axioms excludes_positive

end ResearchVerification.Friedland.GrassmannProjectionCap
