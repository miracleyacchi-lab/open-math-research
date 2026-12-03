import Mathlib

/-! Elementary arithmetic for the forced-parent packet proof. The forest
allocation, cyclotomic normalization and leaf envelopes are proved in README.md,
not in this file. Uncompiled candidate; no claim of original H2 closure. -/
namespace Erdos1052ForcedParent

theorem parent_gap (x F : ℚ) (hx : 0 < x) (hxb : x ≤ 1/64)
    (hl : 1+(63/64)*x ≤ F)
    (hu : F*((1-x/3)*(1-5*x/8)) ≤ 1) : False := by
  have hp : 0 ≤ (1-x/3)*(1-5*x/8) :=
    mul_nonneg (by linarith) (by linarith)
  have hs : x*x ≤ x/64 := by
    nlinarith [mul_nonneg (le_of_lt hx) (sub_nonneg.mpr hxb)]
  have hc : 0 ≤ x*x*x := mul_nonneg (mul_nonneg (le_of_lt hx) (le_of_lt hx)) (le_of_lt hx)
  have hlarge : 1 < (1+(63/64)*x)*((1-x/3)*(1-5*x/8)) := by
    nlinarith only [hx, hs, hc]
  have hm := mul_le_mul_of_nonneg_right hl hp
  exact (not_lt_of_ge hu) (lt_of_lt_of_le hlarge hm)

theorem charge_one_forces_seven_gap (F : ℚ)
    (hl : 320/257 ≤ F) (hu : F ≤ 40/33) : False := by linarith

theorem charge_two_impossible (F : ℚ)
    (hl : 400/257 ≤ F) (hu : F < 3/2) : False := by linarith

theorem charge_three_impossible (F : ℚ)
    (hl : 500/257 ≤ F) (hu : F < 3/2) : False := by linarith

theorem weighted_budget (X T B E : ℕ) (hT : 2 ≤ T) (hE : E ≤ 1)
    (h : T+4*B ≤ X+3*E) : B ≤ (X+1)/4 := by omega

theorem weighted_budget_no_exception (X T B : ℕ) (hT : 2 ≤ T)
    (h : T+4*B ≤ X) : B ≤ (X-2)/4 := by omega

theorem total_multiplicity (X T B E m : ℕ) (hT : 2 ≤ T) (hE : E ≤ 1)
    (h : T+4*B ≤ X+3*E) (hm : m ≤ 2*B) : m ≤ 2*((X+1)/4) := by omega

theorem even_progression_count (m : ℕ) : m ≤ 2*((m+1)/2) := by omega

theorem odd_plus_zero_count (m : ℕ) : m ≤ 2*(1+m/2) := by omega

#print axioms parent_gap
#print axioms charge_one_forces_seven_gap
#print axioms charge_two_impossible
#print axioms charge_three_impossible
#print axioms weighted_budget
#print axioms weighted_budget_no_exception
#print axioms total_multiplicity
#print axioms even_progression_count
#print axioms odd_plus_zero_count
end Erdos1052ForcedParent
