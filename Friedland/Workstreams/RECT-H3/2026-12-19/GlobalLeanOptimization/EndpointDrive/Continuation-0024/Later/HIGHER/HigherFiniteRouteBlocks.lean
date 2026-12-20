import HigherFiniteConcaveBlocks

namespace RectangularH3.LowDeficit

/-- Refined SMALL route: the second bound is the integer numerator
of Q+1+L/D, not E+L+L/D. -/
theorem higher_refined_small_f_interval (L D k lo hi f : ℤ)
    (hD : 0 ≤ D) (hlo : lo ≤ f) (hhi : f ≤ hi)
    (hends : ∀ x, (x = lo ∨ x = hi) →
      (L+x)^2*D ≤ k*L*x*D ∧ ((2*L+x)*x*D+L^2*x) ≤ k*L*x*D) :
    (L+f)^2*D ≤ k*L*f*D ∧ (2*L+f)*f*D+L^2*f ≤ k*L*f*D := by
  have h₀ := hends lo (Or.inl rfl)
  have h₁ := hends hi (Or.inr rfl)
  constructor
  · have H := higher_quad_interval_nonneg (-D) (k*L*D-2*L*D) (-(L^2*D))
      lo hi f (by omega) hlo hhi (by nlinarith only [h₀.1]) (by nlinarith only [h₁.1])
    nlinarith only [H]
  · have H := higher_quad_interval_nonneg (-D) (k*L*D-2*L*D-L^2) 0
      lo hi f (by omega) hlo hhi (by nlinarith only [h₀.2]) (by nlinarith only [h₁.2])
    nlinarith only [H]

/-- LARGE route reduced to C1: use the additive integer guard of
manuscript (3), without performing truncated subtraction. -/
theorem higher_refined_large_f_interval (L D W k ηn ηd lo hi f : ℤ)
    (hD : 0 ≤ D) (hW : 0 ≤ W) (he : 0 ≤ ηd) (hlo : lo ≤ f) (hhi : f ≤ hi)
    (hends : ∀ x, (x = lo ∨ x = hi) →
      L^3+W*x^2 ≤ x*D*L+W*L^2 ∧ (L+x)^2*D*ηd ≤ k*L*x*D*ηn) :
    L^3+W*f^2 ≤ f*D*L+W*L^2 ∧ (L+f)^2*D*ηd ≤ k*L*f*D*ηn := by
  have h₀ := hends lo (Or.inl rfl)
  have h₁ := hends hi (Or.inr rfl)
  constructor
  · have H := higher_quad_interval_nonneg (-W) (D*L) (W*L^2-L^3)
      lo hi f (by omega) hlo hhi (by nlinarith only [h₀.1]) (by nlinarith only [h₁.1])
    nlinarith only [H]
  · have hDe : 0 ≤ D*ηd := mul_nonneg hD he
    have H := higher_quad_interval_nonneg (-(D*ηd)) (k*L*D*ηn-2*L*D*ηd) (-(L^2*D*ηd))
      lo hi f (by omega) hlo hhi (by nlinarith only [h₀.2]) (by nlinarith only [h₁.2])
    nlinarith only [H]

#print axioms higher_refined_small_f_interval
#print axioms higher_refined_large_f_interval
end RectangularH3.LowDeficit
