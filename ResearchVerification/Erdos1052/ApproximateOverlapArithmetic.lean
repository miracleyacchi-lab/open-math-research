import Mathlib

namespace ResearchVerification

/-- Multiplication of two rational-separation certificates at a common cut. -/
theorem approximate_overlap_gap_product
    (r u c j z e f : ℝ)
    (_hr : 0 ≤ r) (hu : 0 ≤ u) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hcj : c * j ≤ z + 1)
    (h₁ : 1 ≤ r * c * e) (h₂ : 1 < 2 * u * r * j * f) :
    1 < 2 * u * r^2 * (z + 1) * e * f := by
  have hpos : 0 ≤ 2 * u * r^2 * e * f := by positivity
  calc
    1 < 2 * u * r * j * f := h₂
    _ ≤ (r * c * e) * (2 * u * r * j * f) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ 2 * u * r * j * f)
    _ = (2 * u * r^2 * e * f) * (c * j) := by ring
    _ ≤ (2 * u * r^2 * e * f) * (z + 1) := mul_le_mul_of_nonneg_left hcj hpos
    _ = 2 * u * r^2 * (z + 1) * e * f := by ring

/-- Square-root scale in the nonincreasing-transfer case. -/
theorem approximate_overlap_square_root_scale
    (r u z e f theta : ℝ)
    (_hr : 0 ≤ r) (hu : 0 ≤ u) (hz : 1 ≤ z)
    (_he : 0 ≤ e) (hf : 0 ≤ f) (ht : 0 ≤ theta)
    (he' : e ≤ 2 * theta) (hf' : f ≤ 7 * theta)
    (h : 1 < 2 * u * r^2 * (z + 1) * e * f) :
    1 < 56 * u * r^2 * z * theta^2 := by
  have hef : e * f ≤ (2 * theta) * (7 * theta) :=
    mul_le_mul he' hf' hf (by positivity)
  have hp : 0 ≤ 2 * u * r^2 * (z + 1) := by positivity
  have hq : 0 ≤ 2 * u * r^2 * ((2 * theta) * (7 * theta)) := by positivity
  calc
    1 < 2 * u * r^2 * (z + 1) * e * f := h
    _ = (2 * u * r^2 * (z + 1)) * (e * f) := by ring
    _ ≤ (2 * u * r^2 * (z + 1)) * ((2 * theta) * (7 * theta)) :=
      mul_le_mul_of_nonneg_left hef hp
    _ = (2 * u * r^2 * ((2 * theta) * (7 * theta))) * (z + 1) := by ring
    _ ≤ (2 * u * r^2 * ((2 * theta) * (7 * theta))) * (2 * z) :=
      mul_le_mul_of_nonneg_left (by linarith) hq
    _ = 56 * u * r^2 * z * theta^2 := by ring

#print axioms approximate_overlap_gap_product
#print axioms approximate_overlap_square_root_scale

end ResearchVerification
