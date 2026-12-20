import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangularH3.LowDeficit

/-- Exact certificate for an entire integer interval. No division or
floating-point arithmetic is used, so the same endpoint check applies
to every deficit in the block. -/
theorem higher_quad_interval_nonneg
    (A B C lo hi x : ℤ) (hA : A ≤ 0) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hleft : 0 ≤ A*lo^2+B*lo+C) (hright : 0 ≤ A*hi^2+B*hi+C) :
    0 ≤ A*x^2+B*x+C := by
  by_cases he : hi=lo
  · have hx : x=lo := by omega
    rwa [hx]
  have hw : 0 < hi-lo := by omega
  have hc : (hi-lo)*(A*x^2+B*x+C) =
      (hi-x)*(A*lo^2+B*lo+C) + (x-lo)*(A*hi^2+B*hi+C) +
      (-A)*(hi-lo)*(x-lo)*(hi-x) := by ring
  have hp : 0 ≤ (hi-lo)*(A*x^2+B*x+C) := by
    rw [hc]
    exact add_nonneg
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hhi) hleft)
        (mul_nonneg (sub_nonneg.mpr hlo) hright))
      (mul_nonneg
        (mul_nonneg (mul_nonneg (neg_nonneg.mpr hA) hw.le) (sub_nonneg.mpr hlo))
        (sub_nonneg.mpr hhi))
  exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using hp) hw

/-- For one candidate k and one fixed lower c, all three ordinary scalar
tests are concurrent concave inequalities in f=E-L in their exact
integer-denominator form. This block test is the C=max(C1,C2,C3) branch,
not a reinterpretation of unnormalized E as Q. -/
theorem higher_common_f_interval (L c D k lo hi f : ℤ)
    (hD : 0 ≤ D) (hc : 0 ≤ c) (hlo : lo ≤ f) (hhi : f ≤ hi)
    (hends : ∀ x, (x = lo ∨ x = hi) →
      (L+x)^2*D ≤ k*L*x*D ∧
      (L+x)*x*D+c*L^2 ≤ k*L*x*D ∧
      L*x*D+x*x*c+L^2*D ≤ k*L*x*D) :
    (L+f)^2*D ≤ k*L*f*D ∧
      (L+f)*f*D+c*L^2 ≤ k*L*f*D ∧
      L*f*D+f*f*c+L^2*D ≤ k*L*f*D := by
  have h₀ := hends lo (Or.inl rfl)
  have h₁ := hends hi (Or.inr rfl)
  refine ⟨?_,?_,?_⟩
  · have H := higher_quad_interval_nonneg (-D) (k*L*D-2*L*D) (-(L^2*D))
      lo hi f (by omega) hlo hhi (by nlinarith only [h₀.1]) (by nlinarith only [h₁.1])
    nlinarith only [H]
  · have H := higher_quad_interval_nonneg (-D) (k*L*D-L*D) (-(c*L^2))
      lo hi f (by omega) hlo hhi (by nlinarith only [h₀.2.1]) (by nlinarith only [h₁.2.1])
    nlinarith only [H]
  · have H := higher_quad_interval_nonneg (-c) (k*L*D-L*D) (-(L^2*D))
      lo hi f (by omega) hlo hhi (by nlinarith only [h₀.2.2]) (by nlinarith only [h₁.2.2])
    nlinarith only [H]

#print axioms higher_quad_interval_nonneg
#print axioms higher_common_f_interval
end RectangularH3.LowDeficit
