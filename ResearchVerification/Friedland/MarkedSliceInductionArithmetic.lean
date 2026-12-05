import Mathlib

namespace ResearchVerification.Friedland

/-- Arithmetic part of the nonlargest-axis decrement, not a tensor-rank theorem. -/
theorem nonlargestMarkedSliceBudget (u v n : ℤ)
    (hu : 5 ≤ u) (huv : u ≤ v) (hn : 1 ≤ n) (hnv : n ≤ v) :
    (n + u + v - 2) * (n + u + v - 3) < u * v * (u + v - 2) := by
  have h0 : (n + u + v - 2) * (n + u + v - 3) ≤
      (u + 2 * v - 2) * (u + 2 * v - 3) := by
    apply mul_le_mul <;> omega
  have h1 : 0 ≤ (u - 5) * v ^ 2 := mul_nonneg (by omega) (sq_nonneg v)
  have h2 : 0 ≤ (u - 4) * (u - 2) * v :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have h3 : 0 ≤ (v - u + 2) * (v + u - 2) := mul_nonneg (by omega) (by omega)
  have h4 : 0 < 2 * v + u - 2 := by omega
  have hid : u * v * (u + v - 2) - (u + 2 * v - 2) * (u + 2 * v - 3) =
      (u - 5) * v ^ 2 + (u - 4) * (u - 2) * v +
        (v - u + 2) * (v + u - 2) + (2 * v + u - 2) := by ring
  exact lt_of_le_of_lt h0 (by nlinarith only [h1, h2, h3, h4, hid])

/-- Count bound once the geometric endpoint toll and individual gain bound are known. -/
theorem markedSliceTransferCap (delta projected gain count D width n : ℕ)
    (hdelta : delta = projected + gain)
    (hD : count ≤ D) (hw : count ≤ width - 1)
    (hg : gain ≤ count * (n - 2)) :
    delta ≤ projected + min D (width - 1) * (n - 2) := by
  have hc : count ≤ min D (width - 1) := le_min hD hw
  have hg' := le_trans hg (Nat.mul_le_mul_right (n - 2) hc)
  omega

end ResearchVerification.Friedland
