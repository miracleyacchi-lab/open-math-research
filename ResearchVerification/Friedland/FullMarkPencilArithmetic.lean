import Mathlib

namespace ResearchVerification
namespace Friedland

/-- The shifted product bound in the largest-axis one-mark, one-line case. -/
theorem fullMarkPencil_shiftedProduct (q u v n : ℤ)
    (h : u * v = q * (n + u + v - 2) + 2)
    (hn : n ≤ u + v - 2) (hq : 0 ≤ q) :
    (u - 2*q) * (v - 2*q) ≤ 4*q*q - 4*q + 2 := by
  have hm := mul_le_mul_of_nonneg_left hn hq
  nlinarith

/-- In this case a smallest axis cannot reach four times the group count. -/
theorem fullMarkPencil_smallAxis (q u v : ℤ) (hq : 1 ≤ q) (huv : u ≤ v)
    (hp : (u - 2*q) * (v - 2*q) ≤ 4*q*q - 4*q + 2) : u < 4*q := by
  by_contra! hb
  have hA : 0 ≤ u - 2*q := by linarith
  have h1 : (2*q)*(2*q) ≤ (u - 2*q)*(v - 2*q) := by
    calc
      (2*q)*(2*q) ≤ (u - 2*q)*(2*q) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (u - 2*q)*(v - 2*q) :=
        mul_le_mul_of_nonneg_left (by linarith) hA
  nlinarith

/-- Arithmetic sufficient condition for full sampling of the chosen cluster. -/
theorem fullMarkPencil_samplingFull (q C P m : ℕ)
    (hm : m ≤ C) (h1 : m ≤ 2*q+1+P) (h2 : m+m ≤ C+2*q+1) :
    m ≤ 2*q+1+min (C-m) P := by
  by_cases h : C-m ≤ P
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right (by omega : P ≤ C-m)]
    exact h1

end Friedland
end ResearchVerification
