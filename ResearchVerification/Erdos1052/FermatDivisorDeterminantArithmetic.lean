import Mathlib

namespace ResearchVerification.Erdos1052.FermatDivisorDeterminantArithmetic

-- Arithmetic endpoints only; the prime-forest argument is not formalized.
theorem core_residue (G R n b k J M : ℤ)
    (h : 2 * R * n + 2 * G * M = 2 * k * G * R - (b - J)) :
    G ∣ 2 * R * n + b - J := by
  refine ⟨2 * k * R - 2 * M, ?_⟩
  linear_combination h

theorem determinant_dvd (A u v r J K : ℤ)
    (h : A ∣ u * r - J) (h' : A ∣ v * r - K) :
    A ∣ v * J - u * K := by
  rcases h with ⟨x, hx⟩
  rcases h' with ⟨y, hy⟩
  refine ⟨u * y - v * x, ?_⟩
  calc
    v * J - u * K = u * (v * r - K) - v * (u * r - J) := by ring
    _ = A * (u * y - v * x) := by rw [hx, hy]; ring

theorem scaled_determinant_dvd (A g u v J K : ℤ)
    (h : A ∣ v * J - u * K) :
    g * A ∣ (g * v) * J - (g * u) * K := by
  rcases h with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  calc
    (g * v) * J - (g * u) * K = g * (v * J - u * K) := by ring
    _ = (g * A) * x := by rw [hx]; ring

theorem lock_small (A x : ℤ) (hA : 0 < A) (hd : A ∣ x)
    (hlo : -A < x) (hhi : x < A) : x = 0 := by
  rcases hd with ⟨k, hk⟩
  by_contra hn
  have hk0 : k ≠ 0 := by
    intro h
    simp [h] at hk
    exact hn hk
  rcases lt_or_gt_of_ne hk0 with hn' | hp'
  · have hn'' : k ≤ -1 := by omega
    have hm : A * k ≤ A * (-1) := mul_le_mul_of_nonneg_left hn'' (le_of_lt hA)
    rw [← hk] at hm
    linarith
  · have hp'' : 1 ≤ k := by omega
    have hm : A * 1 ≤ A * k := mul_le_mul_of_nonneg_left hp'' (le_of_lt hA)
    rw [← hk] at hm
    linarith

end ResearchVerification.Erdos1052.FermatDivisorDeterminantArithmetic
#print axioms ResearchVerification.Erdos1052.FermatDivisorDeterminantArithmetic.core_residue
#print axioms ResearchVerification.Erdos1052.FermatDivisorDeterminantArithmetic.determinant_dvd
#print axioms ResearchVerification.Erdos1052.FermatDivisorDeterminantArithmetic.scaled_determinant_dvd
#print axioms ResearchVerification.Erdos1052.FermatDivisorDeterminantArithmetic.lock_small
