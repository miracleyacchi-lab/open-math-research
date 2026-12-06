import Mathlib

namespace ResearchVerification.Erdos1052.CommonCoreDefectArithmetic

/-- The unique representative in a full residue interval. -/
theorem small_residue_unique (m x y k : ℤ)
    (hm : 0 < m) (hx : 0 ≤ x) (hx' : x < m)
    (hy : 0 ≤ y) (hy' : y < m) (he : x - y = m*k) : x = y := by
  by_cases hp : 0 < k
  · have hk : 1 ≤ k := by omega
    have hl : m*1 ≤ m*k := mul_le_mul_of_nonneg_left hk hm.le
    omega
  · by_cases hn : k < 0
    · have hk : k ≤ -1 := by omega
      have hl : m*k ≤ m*(-1) := mul_le_mul_of_nonneg_left hk hm.le
      omega
    · have hk : k = 0 := by omega
      simp [hk] at he
      omega

/-- An ordinary root equal to 1 mod 4 cannot have a singleton
    multiplier with own 2-charge at least two. -/
theorem no_even_root_exception (p h b : ℕ)
    (hp : p % 4 = 1) (hh : 2 ≤ h) (he : 2^h*b = p+1) : False := by
  have hd : 4 ∣ 2^h := by
    refine ⟨2^(h-2), ?_⟩
    calc
      2^h = 2^(2+(h-2)) := by congr 1; omega
      _ = 4*2^(h-2) := by rw [pow_add]; norm_num
  obtain ⟨z, hz⟩ := hd
  have hdiv : 4 ∣ p+1 := by
    refine ⟨z*b, ?_⟩
    rw [← he, hz]
    ring
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  omega

/-- Elementary size bound in the odd source exceptional case. -/
theorem odd_exception_size (k : ℕ) : 2^(k+3)+1 ≤ 3^(k+2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    calc
      2^(k.succ+3)+1 = 2*2^(k+3)+1 := by
        rw [show k.succ+3=(k+3)+1 by omega, pow_succ]
        ring
      _ ≤ 3*(2^(k+3)+1) := by omega
      _ ≤ 3*3^(k+2) := Nat.mul_le_mul_left 3 ih
      _ = 3^(k.succ+2) := by
        rw [show k.succ+2=(k+2)+1 by omega, pow_succ]
        ring

#print axioms small_residue_unique
#print axioms no_even_root_exception
#print axioms odd_exception_size

end ResearchVerification.Erdos1052.CommonCoreDefectArithmetic
