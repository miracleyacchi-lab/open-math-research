import Mathlib

/- Uncompiled helper for the Fourier-degree argument, not official H2. -/
namespace OddCutArithmeticDraft

theorem complement_support_vanish {ι R : Type*} [Zero R]
    (c : ι → R) (size : ι → ℕ) (opp : ι → ι) (N d : ℕ)
    (hN : 2*d < N) (hsize : ∀ i, size i + size (opp i) = N)
    (hdeg : ∀ i, d < size i → c i = 0)
    (hsym : ∀ i, c i = c (opp i)) : ∀ i, c i = 0 := by
  intro i
  by_cases hi : d < size i
  · exact hdeg i hi
  · rw [hsym i]
    exact hdeg (opp i) (by have h := hsize i; omega)

theorem odd_cut_full_five_bound (R weight P e : ℕ)
    (hweight : 0 < weight) (hR : 7*5^P ≤ 5*R)
    (hnorm : R*weight < 5^e+1) (he : 1 ≤ e) :
    7*5^P*weight < 6*5^e := by
  have he5 : 5 ≤ 5^e := by
    calc
      5 = 5^1 := by norm_num
      _ ≤ 5^e := Nat.pow_le_pow_right (by decide) he
  have hmul := Nat.mul_le_mul_right weight hR
  have hmul' := Nat.mul_lt_mul_of_pos_left hnorm (by decide : 0 < (5:ℕ))
  nlinarith

end OddCutArithmeticDraft
