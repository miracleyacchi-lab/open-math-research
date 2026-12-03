import Mathlib

/-!
Elementary arithmetic for the two-source curve argument, 2026-12-03.
This is a standalone candidate, NOT the original H2 proof.
The transcendence input (Matveev) and forest derivation are not formalized here.
No Lean runtime was available when writing this file.
-/

namespace Erdos1052SourceCurve

/-- The exact two-source identities imply positive errors, strict abundance
    inequality, and the elementary bounds used for polynomial perturbation. -/
theorem transfer_bounds
    (u v z w r s q : ℚ)
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hr : 0 < r) (hs : 0 < s)
    (hrq : r ≤ 2 * q) (hsq : s ≤ q)
    (huz : u * (1 + r) = z)
    (hvw : v * (1 + s) = w)
    (hzw : z * w = 2) :
    1 < z ∧ z < 2 ∧ 1 < w ∧ w < 2 ∧ u * v < 2 ∧
      0 < z - u ∧ z - u < 4 * q ∧
      0 < w - v ∧ w - v < 2 * q := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hdu : z - u = u * r := by nlinarith only [huz]
  have hdv : w - v = v * s := by nlinarith only [hvw]
  have hdu0 : 0 < z - u := by rw [hdu]; exact mul_pos hu0 hr
  have hdv0 : 0 < w - v := by rw [hdv]; exact mul_pos hv0 hs
  have hz1 : 1 < z := by linarith
  have hw1 : 1 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hw0 : 0 < w := by linarith
  have hz2 : z < 2 := by
    have h := mul_pos hz0 (sub_pos.mpr hw1)
    nlinarith only [h, hzw]
  have hw2 : w < 2 := by
    have h := mul_pos (sub_pos.mpr hz1) hw0
    nlinarith only [h, hzw]
  have hu2 : u < 2 := by linarith
  have hv2 : v < 2 := by linarith
  have huv : u * v < 2 := by
    have h₁ := mul_pos hdu0 hv0
    have h₂ := mul_pos hz0 hdv0
    nlinarith only [h₁, h₂, hzw]
  have hduq : z - u < 4 * q := by
    have h := mul_pos (sub_pos.mpr hu2) hr
    nlinarith only [h, hdu, hrq]
  have hdvq : w - v < 2 * q := by
    have h := mul_pos (sub_pos.mpr hv2) hs
    nlinarith only [h, hdv, hsq]
  exact ⟨hz1, hz2, hw1, hw2, huv, hdu0, hduq, hdv0, hdvq⟩

/-- The perturbation estimate for any affine equation satisfied at (u,v). -/
theorem affine_perturbation
    (u v z w q A B C : ℚ)
    (h : A * u + B * v + C = 0)
    (hzu0 : 0 ≤ z - u) (hzu : z - u ≤ 4 * q)
    (hwv0 : 0 ≤ w - v) (hwv : w - v ≤ 2 * q) :
    |A * z + B * w + C| ≤ (4 * |A| + 2 * |B|) * q := by
  have heq : A * z + B * w + C = A * (z - u) + B * (w - v) := by
    nlinarith only [h]
  have hA : |A| * (z - u) ≤ |A| * (4 * q) :=
    mul_le_mul_of_nonneg_left hzu (abs_nonneg A)
  have hB : |B| * (w - v) ≤ |B| * (2 * q) :=
    mul_le_mul_of_nonneg_left hwv (abs_nonneg B)
  calc
    |A * z + B * w + C| = |A * (z - u) + B * (w - v)| := by rw [heq]
    _ ≤ |A * (z - u)| + |B * (w - v)| := abs_add_le _ _
    _ = |A| * (z - u) + |B| * (w - v) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hzu0, abs_of_nonneg hwv0]
    _ ≤ (4 * |A| + 2 * |B|) * q := by nlinarith only [hA, hB]

/-- Once the transfer and source abundance are fixed, the correction is unique. -/
theorem correction_injective (u r s : ℚ) (hu : 0 < u)
    (h : u * (1 + r) = u * (1 + s)) : r = s := by
  have hh : u * (r - s) = 0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt hu))

#print axioms transfer_bounds
#print axioms affine_perturbation
#print axioms correction_injective

end Erdos1052SourceCurve
