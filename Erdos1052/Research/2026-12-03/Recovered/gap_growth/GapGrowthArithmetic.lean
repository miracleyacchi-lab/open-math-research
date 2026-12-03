import Mathlib

/-! Offline auxiliary arithmetic for the ordered-support gap argument.
The official Erdős 1052 H2 declaration is not proved by this file. -/
namespace E1052GapGrowth

/-- Positive separation of two rational values given their integer cross products. -/
theorem cross_gap (N R A D : ℕ) (hr : 0 < R) (hd : 0 < D)
    (h : N * D < A * R) :
    (1 : ℚ) / ((D : ℚ) * (R : ℚ)) ≤
      (A : ℚ) / (D : ℚ) - (N : ℚ) / (R : ℚ) := by
  have hnat : N * D + 1 ≤ A * R := by omega
  have hq : (N : ℚ) * (D : ℚ) + 1 ≤ (A : ℚ) * (R : ℚ) := by
    exact_mod_cast hnat
  have hrq : (0 : ℚ) < (R : ℚ) := by exact_mod_cast hr
  have hdq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hd
  have hh : (1 : ℚ) ≤ (A : ℚ) * (R : ℚ) - (N : ℚ) * (D : ℚ) := by
    linarith
  calc
    (1 : ℚ) / ((D : ℚ) * (R : ℚ)) ≤
        ((A : ℚ) * (R : ℚ) - (N : ℚ) * (D : ℚ)) /
          ((D : ℚ) * (R : ℚ)) :=
      div_le_div_of_nonneg_right hh (mul_nonneg hdq.le hrq.le)
    _ = (A : ℚ) / (D : ℚ) - (N : ℚ) / (R : ℚ) := by
      field_simp [ne_of_gt hrq, ne_of_gt hdq] <;> ring

/-- At a good cut, at least half of the rational separation remains. -/
theorem tail_gap (T F f g : ℚ) (hgap : g ≤ T - f)
    (htail : F - f ≤ g / 2) : g / 2 ≤ T - F := by
  linarith

/-- Linear growth is bounded by doubling once the initial value is positive. -/
theorem affine_doubling (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, a + n ≤ b * 2 ^ n := by
  intro n
  induction n with
  | zero => simpa using hab
  | succ n ih =>
    change a + (n + 1) ≤ b * 2 ^ (n + 1)
    calc
      a + (n + 1) ≤ 2 * (a + n) := by omega
      _ ≤ 2 * (b * 2 ^ n) := Nat.mul_le_mul_left 2 ih
      _ = b * 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- Elementary comparison used in the no-good-cut bitlength estimate. -/
theorem three_mul_le_pow_succ (u : ℕ) (hu : 0 < u) :
    3 * u ≤ (2 : ℕ) ^ (u + 1) := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases hz : u = 0
    · subst u; norm_num
    · have hu' : 0 < u := by omega
      change 3 * (u + 1) ≤ (2 : ℕ) ^ (u + 1 + 1)
      calc
        3 * (u + 1) ≤ 2 * (3 * u) := by omega
        _ ≤ 2 * 2 ^ (u + 1) := Nat.mul_le_mul_left 2 (ih hu')
        _ = 2 ^ (u + 1 + 1) := by rw [pow_succ (2 : ℕ) (u + 1)]; ring

/-- No-good-cut inequality implies that the next bitlength is less than 2U. -/
theorem bitlength_bound (U k : ℕ) (hU : 0 < U)
    (h : (2 : ℕ) ^ k < 2 ^ (U - 1) * (U + k)) : k < 2 * U := by
  by_contra! hk
  let j := k - 2 * U
  have he : k = 2 * U + j := by dsimp [j]; omega
  have hlin := affine_doubling (3 * U) (2 ^ (U + 1))
    (by omega) (three_mul_le_pow_succ U hU) j
  have hbound : U + k ≤ (2 : ℕ) ^ (U + 1 + j) := by
    rw [pow_add]
    calc
      U + k = 3 * U + j := by omega
      _ ≤ 2 ^ (U + 1) * 2 ^ j := hlin
  have hmul := Nat.mul_le_mul_left (2 ^ (U - 1)) hbound
  have he2 : U - 1 + (U + 1 + j) = k := by omega
  rw [← pow_add, he2] at hmul
  exact (not_lt_of_ge hmul) h

/-- Exact finite recurrence envelope, with the constant term retained.
The premise is only the local recurrence, not the desired global bound. -/
theorem recurrence_envelope (f : ℕ → ℕ) (u c N : ℕ)
    (h0 : f 0 ≤ u) (hc : c + 1 ≤ u)
    (hstep : ∀ i : ℕ, i < N → f i ≤ (2 * u) * 2 ^ i →
      f (i + 1) ≤ 2 * f i + c + i) :
    ∀ n : ℕ, n ≤ N → f n + c + n + 1 ≤ (u + c + 1) * 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro hn
    simp only [Nat.add_zero, pow_zero, mul_one]
    omega
  | succ n ih =>
    intro hn
    have hi := ih (by omega)
    have hb : u + c + 1 ≤ 2 * u := by omega
    have hfn : f n ≤ (2 * u) * 2 ^ n := by
      calc
        f n ≤ f n + c + n + 1 := by omega
        _ ≤ (u + c + 1) * 2 ^ n := hi
        _ ≤ (2 * u) * 2 ^ n := Nat.mul_le_mul_right _ hb
    have hs := hstep n (by omega) hfn
    change f (n + 1) + c + (n + 1) + 1 ≤ (u + c + 1) * 2 ^ (n + 1)
    calc
      f (n + 1) + c + (n + 1) + 1 ≤ 2 * (f n + c + n + 1) := by omega
      _ ≤ 2 * ((u + c + 1) * 2 ^ n) := Nat.mul_le_mul_left 2 hi
      _ = (u + c + 1) * 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- Arithmetic contradiction between the recurrence envelope and many fast jumps. -/
theorem growth_conflict (u r J s : ℕ) (hr : 1 ≤ r)
    (hs : 4 * u < (2 : ℕ) ^ s) :
    2 * u * 2 ^ (r * (2 * J + s) + 1) < 2 ^ (2 * r * (J + s)) := by
  have hrs : s ≤ r * s := by
    simpa using (Nat.mul_le_mul_right s hr)
  have hpow : (2 : ℕ) ^ s ≤ 2 ^ (r * s) := by
    gcongr
  have hh : 4 * u < (2 : ℕ) ^ (r * s) := lt_of_lt_of_le hs hpow
  have hm : 4 * u * 2 ^ (r * (2 * J + s)) <
      (2 : ℕ) ^ (r * s) * 2 ^ (r * (2 * J + s)) := by
    gcongr
  calc
    2 * u * 2 ^ (r * (2 * J + s) + 1) =
        4 * u * 2 ^ (r * (2 * J + s)) := by rw [pow_succ]; ring
    _ < 2 ^ (r * s) * 2 ^ (r * (2 * J + s)) := hm
    _ = 2 ^ (2 * r * (J + s)) := by
      rw [← pow_add, show r * s + r * (2 * J + s) = 2 * r * (J + s) by ring]

#print axioms cross_gap
#print axioms tail_gap
#print axioms affine_doubling
#print axioms three_mul_le_pow_succ
#print axioms bitlength_bound
#print axioms recurrence_envelope
#print axioms growth_conflict
end E1052GapGrowth
