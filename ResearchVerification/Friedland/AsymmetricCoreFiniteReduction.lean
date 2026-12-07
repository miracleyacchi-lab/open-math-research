import Mathlib

namespace ResearchVerification.Friedland

/-- Signed total budget for unequal head widths at an arbitrary core size. -/
theorem asymmetricCoreBudgetIdentity (s m h k f w₀ w₁ : ℤ)
    (hw : f + w₀ + w₁ = m - h) :
    s * ((h^2-k-(s-1-h)*f-2*(s-1-h)*w₀) +
        (h^2-k-(s-1-h)*f-2*(s-1-h)*w₁)) =
      2*k*(m-1) - 2*((s*(m-h)+k)*(m+s-1)-s*m^2) := by
  have hw' : w₁ = m-h-f-w₀ := by omega
  rw [hw']
  ring

/-- A tail and all exceptional two-step seeds imply the whole half-line. -/
theorem twoStepFiniteReduction (P step : ℕ → Prop) (lo hi : ℕ)
    (htail : ∀ m, hi ≤ m → P m)
    (hseed : ∀ m, lo ≤ m → m < hi → (m < lo + 2 ∨ ¬ step m) → P m)
    (hgrow : ∀ m, lo + 2 ≤ m → step m → P (m - 2) → P m)
    (m : ℕ) (hm : lo ≤ m) : P m := by
  classical
  by_cases ht : hi ≤ m
  · exact htail m ht
  by_cases hl : m < lo + 2
  · exact hseed m hm (by omega) (Or.inl hl)
  by_cases hs : step m
  · exact hgrow m (by omega) hs
      (twoStepFiniteReduction P step lo hi htail hseed hgrow (m - 2) (by omega))
  · exact hseed m hm (by omega) (Or.inr hs)
termination_by m
decreasing_by omega

#print axioms asymmetricCoreBudgetIdentity
#print axioms twoStepFiniteReduction

end ResearchVerification.Friedland
