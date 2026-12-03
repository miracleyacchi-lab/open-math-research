import Mathlib

/-! Arithmetic candidate only. Not connected to the exact forest in this file.
    No local Lean/lake runtime available; compilation and axiom audit pending. -/
namespace Erdos1052FrontierGap

theorem discrete_gap_lower (r d u : ℚ)
    (hr : 0 < r) (hd : 0 ≤ d) (hu : 1 ≤ u) :
    d / (r * (2*r+1)) ≤ d*u / (r * (u+2*r)) := by
  have hp : 0 < r * (2*r+1) := by positivity
  have hq : 0 < r * (u+2*r) := by positivity
  apply (div_le_div_iff₀ hp hq).2
  have h := mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) hd)
    (mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hu))
  nlinarith

theorem discrete_gap_identity (r n z : ℚ)
    (hr : r ≠ 0) (hz : z+1 ≠ 0)
    (hd : 2*r-n ≠ 0) :
    2*z/(z+1)-n/r =
      (2*r-n)*((2*r-n)*z-n)/(r*(((2*r-n)*z-n)+2*r)) := by
  have hden : (2*r-n)*z-n+2*r = (2*r-n)*(z+1) := by ring
  rw [hden]
  field_simp
  <;> ring

#print axioms discrete_gap_lower
#print axioms discrete_gap_identity
end Erdos1052FrontierGap
