import Mathlib

namespace ResearchVerification

/-- A weighted four-cycle is injective when the two determinant products differ.
This is a local linear-algebra helper, not the geometric tangent theorem. -/
theorem rectanglePole_cycle_kernel {K : Type*} [Field K]
    (a b c d e f g h x y z w : K)
    (hb : b ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (hdet : a * c * f * h ≠ b * d * e * g)
    (h1 : a*x + b*z = 0) (h2 : c*y + d*w = 0)
    (h3 : e*x + f*w = 0) (h4 : g*y + h*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have hp : b*g*y = a*h*x := by
    linear_combination b * h4 - h * h1
  have hq : f*c*y = d*e*x := by
    linear_combination f * h2 - d * h3
  have hr : (a*c*f*h - b*d*e*g)*x = 0 := by
    linear_combination (b*g) * hq - (f*c) * hp
  have hx : x = 0 := (mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr hdet)
  have hz : z = 0 := by
    have hz' : b*z = 0 := by simpa [hx] using h1
    exact (mul_eq_zero.mp hz').resolve_left hb
  have hw : w = 0 := by
    have hw' : f*w = 0 := by simpa [hx] using h3
    exact (mul_eq_zero.mp hw').resolve_left hf
  have hy : y = 0 := by
    have hy' : g*y = 0 := by simpa [hz] using h4
    exact (mul_eq_zero.mp hy').resolve_left hg
  exact ⟨hx, hy, hz, hw⟩

/-- The exact number of occupied new coordinates equals the tail threshold minus the core. -/
theorem rectanglePole_threshold (s : ℤ) :
    s^3 - 2*s^2 + 1 - (s-1) = (s-2)*(s-1)*(s+1) := by ring

/-- Retaining the two core arms gives an exact dimension balance. -/
theorem rectanglePole_core_budget (s : ℤ) :
    2*s*((s-1)^2-1) = 2*((s-2)*(s-1)*(s+1)) + 2*(s-2) := by ring

/-- Enough unassigned coordinates remain for the elementary Hall completion. -/
theorem rectanglePole_matching_budget (s : ℤ) (hs : 4 ≤ s) :
    2*(s-1) ≤ (s-2)*(s*(s-2)-1) := by
  have hL : 7 ≤ s*(s-2)-1 := by nlinarith [sq_nonneg (s-4)]
  have hn : 0 ≤ s-2 := by omega
  have hh := mul_le_mul_of_nonneg_left hL hn
  nlinarith

end ResearchVerification
