import Mathlib

/-! Arithmetic candidates only. No external transcendence theorem is formalized. -/
namespace Erdos1052AsymmetricRay

theorem append_affine_error (c B E m : ℤ) :
    m * (c * B - E) - 1 = c * (m * B) - (m * E + 1) := by
  ring

theorem two_factor_expansion (u v : ℚ) :
    (1-u) * (1-v) - (1-u-v) = u*v := by
  ring

theorem stationary_two_factor (u v : ℚ) (h : u+v=0) :
    (1-u)*(1-v) ≤ 1 := by
  have hv : v = -u := by linarith
  rw [hv]
  nlinarith [sq_nonneg u]

theorem strict_exponent_margin (k eta eps : ℚ)
    (h : 0 < 1-(k+1)*eta)
    (he : (1+(k-1)*eta)*eps = (1-(k+1)*eta)/2) :
    (1+(k-1)*eta)*(1+eps) < 2*(1-eta) := by
  rw [mul_add, mul_one, he]
  nlinarith [h]

end Erdos1052AsymmetricRay
