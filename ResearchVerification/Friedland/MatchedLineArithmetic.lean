import Mathlib

namespace ResearchVerification
namespace Friedland

/-- Matched compression preserves the residual dimension budget. -/
theorem matchedSchurBudget (n t d S e : ℤ)
    (h : n * d ≤ t * S) :
    (n - t) * d + t * e ≤ t * (S - d + e) := by
  nlinarith only [h]

/-- The one-group high-remainder case has enough marks for the unmatched rows
and at least two unused marks when each row uses at most `d-2` marks. -/
theorem matchedLineBudget (n t k d m : ℤ)
    (hn : n = t + k) (hk : 1 ≤ k)
    (h : n * d ≤ t * (d + 1)) (hm : m + 2 ≤ d) :
    k * d ≤ t ∧ k * m + 2 ≤ t := by
  rw [hn] at h
  have h₁ : k * d ≤ t := by nlinarith only [h]
  have h₂ := mul_le_mul_of_nonneg_left hm (show 0 ≤ k by omega)
  constructor
  · exact h₁
  · nlinarith only [h₁, h₂, hk]

/-- Arithmetic of the disjoint 2-by-2 coordinate-square packing. -/
theorem matchedLinePacking (U V a b d m : ℤ)
    (ha : 0 ≤ a) (hV : 0 ≤ V - 1)
    (hU : U - 1 ≤ 2 * a) (hV' : V - 1 ≤ 2 * b)
    (hbudget : 2 * d ≤ (U - 1) * (V - 1)) (hm : 2 * m ≤ d + 1) :
    m ≤ a * b := by
  have h₁ := mul_le_mul_of_nonneg_right hU hV
  have h₂ := mul_le_mul_of_nonneg_left hV' (show 0 ≤ 2 * a by omega)
  have hd : d ≤ 2 * (a * b) := by nlinarith only [hbudget, h₁, h₂]
  omega

end Friedland
end ResearchVerification
