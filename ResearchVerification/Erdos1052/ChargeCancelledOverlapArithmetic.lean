import Mathlib

namespace ResearchVerification
namespace Erdos1052.ChargeCancelledOverlap

/-- Integer separation retains a common numerator factor. -/
theorem cancelled_integer_gap (r s n m g r₀ n₀ : ℤ)
    (hg : 0 < g) (hr : r = g * r₀) (hn : n = g * n₀)
    (hne : r * m ≠ s * n) : g ≤ |r * m - s * n| := by
  have hne' : r₀ * m - s * n₀ ≠ 0 := by
    intro h
    apply hne
    rw [hr, hn]
    have he : r₀ * m = s * n₀ := sub_eq_zero.mp h
    calc
      g * r₀ * m = g * (r₀ * m) := by ring
      _ = g * (s * n₀) := by rw [he]
      _ = s * (g * n₀) := by ring
  have hp : 0 < |r₀ * m - s * n₀| := abs_pos.mpr hne'
  have h1 : 1 ≤ |r₀ * m - s * n₀| := by omega
  rw [hr, hn, show g * r₀ * m - s * (g * n₀) = g * (r₀ * m - s * n₀) by ring,
    abs_mul, abs_of_pos hg]
  calc
    g = g * 1 := by ring
    _ ≤ g * |r₀ * m - s * n₀| := mul_le_mul_of_nonneg_left h1 (le_of_lt hg)

/-- Two relative-error terms bound the difference after removing gained factors. -/
theorem relative_overlap_gap (x y : ℚ) (hy : 1 ≤ y) :
    |x / y - 1| ≤ |x - 1| + (y - 1) := by
  have hypos : 0 < y := by linarith
  have hrep : x / y - 1 = (x - y) / y := by field_simp [ne_of_gt hypos]
  rw [hrep, abs_div, abs_of_pos hypos]
  apply (div_le_iff₀ hypos).2
  have htri : |x - y| ≤ |x - 1| + |1 - y| := by
    have h := abs_add_le (x - 1) (1 - y)
    rw [show x - 1 + (1 - y) = x - y by ring] at h
    exact h
  rw [abs_of_nonpos (by linarith : 1 - y ≤ 0)] at htri
  have hh : 0 ≤ |x - 1| + (y - 1) := by
    have := abs_nonneg (x - 1)
    linarith
  nlinarith [mul_nonneg hh (sub_nonneg.mpr hy)]

end Erdos1052.ChargeCancelledOverlap
end ResearchVerification

#print axioms ResearchVerification.Erdos1052.ChargeCancelledOverlap.cancelled_integer_gap
#print axioms ResearchVerification.Erdos1052.ChargeCancelledOverlap.relative_overlap_gap
