import Mathlib

namespace ResearchVerification.Erdos1052.SignedEditRectangleArithmetic

/-- Cross-multiplication certificate for a mixed exact balance. -/
theorem rectangle_cross_mul (x y u c d : ℚ)
    (hy : y ≠ 0)
    (h : x * u * c = 2) (hr : d = x / y) :
    y * u * (c * d) = 2 := by
  rw [hr]
  calc
    y * u * (c * (x / y)) = x * u * c := by
      have hxy : y * (x / y) = x := by
        rw [mul_comm, div_mul_cancel₀ _ hy]
      calc
        y * u * (c * (x / y)) = (y * (x / y)) * u * c := by ring
        _ = x * u * c := by rw [hxy]
    _ = 2 := h

/-- Error bound for a product of two near-unit positive ratios. -/
theorem two_ratio_error (r s t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hr : |r - 1| ≤ t) (hs : |s - 1| ≤ t) :
    |r * s - 1| ≤ 3 * t := by
  have hmul : |r - 1| * |s - 1| ≤ t * t :=
    mul_le_mul hr hs (abs_nonneg _) ht
  have hsq : t * t ≤ t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  calc
    |r * s - 1| = |(r - 1) + (s - 1) + (r - 1) * (s - 1)| := by ring_nf
    _ ≤ |(r - 1) + (s - 1)| + |(r - 1) * (s - 1)| := abs_add_le _ _
    _ ≤ 3 * t := by
      rw [abs_mul]
      linarith [abs_add_le (r - 1) (s - 1)]

#print axioms rectangle_cross_mul
#print axioms two_ratio_error

end ResearchVerification.Erdos1052.SignedEditRectangleArithmetic
