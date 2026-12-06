import Mathlib

namespace ResearchVerification.Friedland

theorem overflow_matching_budget_identity (k q B C : ℤ) :
    (B * (k * q)) * ((k + 1) * q + B + C - 2) - ((k + 1) * q) * B * C =
      B * q * (k * ((k + 1) * q + B - 2) - C) := by
  ring

theorem overflow_matching_column_budget (k q B C : ℤ) (hq : 0 ≤ q)
    (hB : 2 ≤ B) (hk : 0 ≤ k) (hC : C ≤ k * ((k + 1) * q + B - 2)) :
    q * max 0 (C - (k + 1) * (k * q)) ≤ (B - 2) * (k * q) := by
  have hd : k * ((k + 1) * q + B - 2) - (k + 1) * (k * q) = k * (B - 2) := by
    ring
  have h : C - (k + 1) * (k * q) ≤ k * (B - 2) := by
    rw [← hd]
    exact sub_le_sub_right hC _
  have hn : 0 ≤ k * (B - 2) := mul_nonneg hk (sub_nonneg.mpr hB)
  have hm : max 0 (C - (k + 1) * (k * q)) ≤ k * (B - 2) := max_le_iff.mpr ⟨hn, h⟩
  calc
    _ ≤ q * (k * (B - 2)) := mul_le_mul_of_nonneg_left hm hq
    _ = _ := by ring

end ResearchVerification.Friedland
