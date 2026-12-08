import Mathlib

namespace ResearchVerification

/-- Both batches preserve the slope, including a fixed nonzero remainder. -/
theorem adaptiveGridPeriod (u h a b c L M D E t v delta : ℕ)
    (hs : u * (b + c) = h * a + 2 * u + delta)
    (hL : u * L = h * D) (hM : u * M = h * E) :
    u * ((b + L * t) + (c + M * v)) =
      h * (a + D * t + E * v) + 2 * u + delta := by
  calc
    u * ((b + L * t) + (c + M * v)) =
        u * (b + c) + (u * L) * t + (u * M) * v := by ring
    _ = h * (a + D * t + E * v) + 2 * u + delta := by
      rw [hs, hL, hM]
      ring

/-- Exact generator budget for an adaptive one-sided growth summand. -/
theorem adaptiveGridGrowthBudget (n u h p q d k s : ℚ)
    (hn : n = u + h) (hnpos : 0 < n) (hd : 0 ≤ d)
    (hk : n * k = h * p * d) (hs : u * p * q ≤ n * s) :
    d * p * q ≤ d * s + q * k := by
  have hh : n * (d * p * q) ≤ n * (d * s + q * k) := calc
    n * (d * p * q) = d * (u * p * q) + q * (h * p * d) := by
      rw [hn]
      ring
    _ ≤ d * (n * s) + q * (h * p * d) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hs hd) _
    _ = n * (d * s + q * k) := by
      rw [← hk]
      ring
  by_contra! contra
  have hneg : 0 < n * (d * p * q - (d * s + q * k)) :=
    mul_pos hnpos (sub_pos.mpr contra)
  nlinarith only [hh, hneg]

end ResearchVerification
