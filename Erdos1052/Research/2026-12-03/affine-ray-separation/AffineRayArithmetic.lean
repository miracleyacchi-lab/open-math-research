import Mathlib

/-! Arithmetic candidates accompanying the paper proof. Uncompiled.
No statement of the p-adic Subspace Theorem is introduced as an axiom. -/
namespace Erdos1052AffineRay

theorem affine_step (c B E M : ℤ) :
    M * (c * B - E) - 1 = c * (M * B) - (M * E + 1) := by
  ring

theorem affine_error_bound (B E M : ℤ)
    (hE : 0 ≤ E) (hEB : E < B) (hM : 2 ≤ M) :
    0 ≤ M * E + 1 ∧ M * E + 1 < M * B := by
  have hm : 0 ≤ M := by omega
  have hp : E + 1 ≤ B := by omega
  constructor
  · exact add_nonneg (mul_nonneg hm hE) (by norm_num)
  · calc
      M * E + 1 < M * E + M := by omega
      _ = M * (E + 1) := by ring
      _ ≤ M * B := mul_le_mul_of_nonneg_left hp hm

theorem eliminate_two_sources (C D A F c d B U V E delta1 delta2 : ℤ)
    (hb : C * (c * B - E - delta1) = A * U^2 + 1)
    (hf : D * (d * B - E - delta2) = F * V^2 + 1) :
    C * (F * V^2 + 1) - D * (A * U^2 + 1) =
      C * D * ((d-c)*B - (delta2-delta1)) := by
  rw [← hf, ← hb]
  ring

theorem stationary_two_factors (x y : ℚ) (h : x + y = 0) :
    (1-x)*(1-y) ≤ 1 := by
  have hy : y = -x := by linarith
  rw [hy]
  nlinarith [sq_nonneg x]

end Erdos1052AffineRay
