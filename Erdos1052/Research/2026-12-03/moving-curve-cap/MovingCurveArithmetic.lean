import Mathlib

/- Elementary candidates only. These are not the Subspace Theorem,
   nor a formal proof of H2. Not compiled in the current environment. -/
namespace Erdos1052MovingCurveArithmetic

/-- The source normalization has a strictly nontrivial correction to the hyperbola. -/
theorem normalized_product (z u v α β : ℚ) (hz : z ≠ 0)
    (hu : u = z * (1 + α)) (hv : v = z⁻¹ * (1 + β)) :
    u * v = (1 + α) * (1 + β) := by
  rw [hu, hv]
  field_simp [hz] <;> ring

/-- A factor of the limiting hyperbola can be canceled at an actual point. -/
theorem cancel_hyperbola (u v q : ℚ) (h : u * v ≠ 1)
    (hzero : (u * v - 1) * q = 0) : q = 0 := by
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr h)

/-- Primitive scaling does not enlarge a nonnegative product when the factor is >= 1. -/
theorem primitive_scale (x g : ℚ) (hx : 0 ≤ x) (hg : 1 ≤ g) :
    x / g ≤ x := by
  have hp : 0 < g := lt_of_lt_of_le (by norm_num) hg
  apply (div_le_iff₀ hp).2
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hg)]

end Erdos1052MovingCurveArithmetic
