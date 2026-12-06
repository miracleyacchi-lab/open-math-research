import Mathlib

namespace ResearchVerification
namespace DirectRootChargeArithmetic

theorem five_pow_mod_three (w : ℕ) :
    5 ^ w % 3 = if w % 2 = 0 then 1 else 2 := by
  induction w with
  | zero => norm_num
  | succ w ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases (show w % 2 = 0 ∨ w % 2 = 1 by omega) with hw | hw
    · have hs : (w + 1) % 2 = 1 := by omega
      norm_num [hw, Nat.succ_eq_add_one, hs]
    · have hs : (w + 1) % 2 = 0 := by omega
      norm_num [hw, Nat.succ_eq_add_one, hs]

theorem row_two_charge_even (p w J : ℕ) (hp : p % 3 = 1)
    (hJ : J % 3 = 1) (hrow : p + 1 = 2 * 5 ^ w * J) : w % 2 = 0 := by
  have h : (p + 1) % 3 = 2 := by omega
  by_contra hn
  have hw : w % 2 = 1 := by omega
  have hm : (2 * 5 ^ w) % 3 = 1 := by
    calc
      (2 * 5 ^ w) % 3 = ((2 % 3) * (5 ^ w % 3)) % 3 :=
        Nat.mul_mod 2 (5 ^ w) 3
      _ = 1 := by
        rw [five_pow_mod_three] <;> norm_num [hw]
  have hz : (2 * 5 ^ w * J) % 3 = 1 := by
    calc
      (2 * 5 ^ w * J) % 3 = (((2 * 5 ^ w) % 3) * (J % 3)) % 3 :=
        Nat.mul_mod (2 * 5 ^ w) J 3
      _ = 1 := by rw [hm, hJ] <;> norm_num
  rw [hrow, hz] at h
  omega

theorem row_four_charge_odd (p w J : ℕ) (hp : p % 3 = 1)
    (hJ : J % 3 = 1) (hrow : p + 1 = 4 * 5 ^ w * J) : w % 2 = 1 := by
  have h : (p + 1) % 3 = 2 := by omega
  by_contra hn
  have hw : w % 2 = 0 := by omega
  have hm : (4 * 5 ^ w) % 3 = 1 := by
    calc
      (4 * 5 ^ w) % 3 = ((4 % 3) * (5 ^ w % 3)) % 3 :=
        Nat.mul_mod 4 (5 ^ w) 3
      _ = 1 := by
        rw [five_pow_mod_three] <;> norm_num [hw]
  have hz : (4 * 5 ^ w * J) % 3 = 1 := by
    calc
      (4 * 5 ^ w * J) % 3 = (((4 * 5 ^ w) % 3) * (J % 3)) % 3 :=
        Nat.mul_mod (4 * 5 ^ w) J 3
      _ = 1 := by rw [hm, hJ] <;> norm_num
  rw [hrow, hz] at h
  omega

theorem prod_mod_eight_one (xs : List ℕ) (h : ∀ p ∈ xs, p % 8 = 1) :
    xs.prod % 8 = 1 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx : x % 8 = 1 := h x (by simp)
    have ht : ∀ p ∈ xs, p % 8 = 1 := by
      intro p hp
      exact h p (by simp [hp])
    rw [List.prod_cons, Nat.mul_mod, hx, ih ht]

theorem prod_mod_eight_three_has_witness (xs : List ℕ)
    (h : ∀ p ∈ xs, p % 8 = 1 ∨ p % 8 = 3)
    (hp : xs.prod % 8 = 3) : ∃ p ∈ xs, p % 8 = 3 := by
  by_contra hn
  have ht : ∀ p ∈ xs, p % 8 = 1 := by
    intro p hmem
    rcases h p hmem with h1 | h3
    · exact h1
    · exact False.elim (hn ⟨p, hmem, h3⟩)
  have h1 := prod_mod_eight_one xs ht
  omega

end DirectRootChargeArithmetic
end ResearchVerification
