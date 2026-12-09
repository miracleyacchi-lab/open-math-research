import Mathlib

-- Uncompiled arithmetic helper only; not a proof of the official H2.
namespace CRTSignedCutDraft

theorem least_positive_shift (j j₀ m : ℤ)
    (hm : 0 < m) (hj : 0 < j) (h₀ : 0 < j₀) (h₁ : j₀ ≤ m)
    (hc : ∃ k : ℤ, j = j₀ + m * k) : j₀ ≤ j := by
  obtain ⟨k, hk⟩ := hc
  by_contra! hn
  have hkneg : k < 0 := by
    by_contra! hnₖ
    have h := mul_nonneg (le_of_lt hm) hnₖ
    omega
  have hk1 : k ≤ -1 := by omega
  have h := mul_le_mul_of_nonneg_left hk1 (le_of_lt hm)
  rw [mul_neg_one] at h
  omega

theorem least_nonnegative_shift (j j₀ m : ℤ)
    (hm : 0 < m) (hj : 0 ≤ j) (h₀ : 0 ≤ j₀) (h₁ : j₀ < m)
    (hc : ∃ k : ℤ, j = j₀ + m * k) : j₀ ≤ j := by
  obtain ⟨k, hk⟩ := hc
  by_contra! hn
  have hkneg : k < 0 := by
    by_contra! hnₖ
    have h := mul_nonneg (le_of_lt hm) hnₖ
    omega
  have hk1 : k ≤ -1 := by omega
  have h := mul_le_mul_of_nonneg_left hk1 (le_of_lt hm)
  rw [mul_neg_one] at h
  omega

theorem combine_signed_norm (B C R j j₀ weight cap : ℤ)
    (hB : 0 ≤ B) (hweight : 0 ≤ weight)
    (hj : j₀ ≤ j) (hR : R = C - j * B)
    (hNorm : (-R) * weight < cap) : (j₀ * B - C) * weight < cap := by
  have hm := mul_le_mul_of_nonneg_right hj hB
  have hlow : j₀ * B - C ≤ -R := by omega
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlow hweight) hNorm

end CRTSignedCutDraft
