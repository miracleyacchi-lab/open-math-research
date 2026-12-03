/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib

/-! Research-only arithmetic candidates. Actual forest lifting and the
finite-orbit argument are proved on paper; kernel verification is pending. -/
namespace Erdos1052MultiplierVariation

theorem affine_step_shift {M x y : ℤ} (h : y + 1 = M*x) :
    (M-1)*y-1 = M*((M-1)*x-1) := by
  linear_combination (M-1)*h

theorem affine_shift_iterate (M : ℤ) (q : ℕ → ℤ)
    (h : ∀ i, q (i+1)+1 = M*q i) (j : ℕ) :
    (M-1)*q j-1 = M^j*((M-1)*q 0-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      (M-1)*q (j+1)-1 = M*((M-1)*q j-1) := affine_step_shift (h j)
      _ = M^(j+1)*((M-1)*q 0-1) := by rw [ih, pow_succ]; ring

theorem odd_multiplier_mod_three {p q : ℤ}
    (heq : (q+1)%3 = (2*p)%3) (hp : p%3 ≠ 0) (hq : q%3 ≠ 0) :
    p%3 = 1 ∧ q%3 = 1 := by omega

theorem even_multiplier_mod_three {p q : ℤ}
    (heq : (q+1)%3 = p%3) (hp : p%3 ≠ 0) (hq : q%3 ≠ 0) :
    p%3 = 2 ∧ q%3 = 1 := by omega

theorem first_odd_class_mod_five {p q : ℤ}
    (heq : (q+1)%5 = (2*p)%5)
    (hp : p%5 = 1 ∨ p%5 = 2 ∨ p%5 = 3) (hq : q%5 ≠ 0) :
    (p%5 = 1 ∧ q%5 = 1) ∨ (p%5 = 2 ∧ q%5 = 3) := by omega

theorem third_odd_class_mod_five {p q : ℤ}
    (heq : (q+1)%5 = (3*p)%5)
    (hp : p%5 = 1 ∨ p%5 = 2 ∨ p%5 = 3) (hq : q%5 ≠ 0) :
    (p%5 = 1 ∧ q%5 = 2) ∨ (p%5 = 3 ∧ q%5 = 3) := by omega

theorem variation_critical_card_arithmetic {L B r J C : ℕ}
    (hb : B+r ≤ L) (hc : C ≤ 2*(L+B)+J) :
    C+2*r ≤ 4*L+J := by omega

theorem good_blocks_card_arithmetic {L B D S J : ℕ}
    (hb : B ≤ L) (hs : S ≤ L+B+D) (hj : J ≤ 5*S+2*D) :
    J ≤ 10*L+7*D := by omega

#print axioms affine_step_shift
#print axioms affine_shift_iterate
#print axioms odd_multiplier_mod_three
#print axioms even_multiplier_mod_three
#print axioms first_odd_class_mod_five
#print axioms third_odd_class_mod_five
#print axioms variation_critical_card_arithmetic
#print axioms good_blocks_card_arithmetic
end Erdos1052MultiplierVariation
