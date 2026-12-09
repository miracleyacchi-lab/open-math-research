import Mathlib

/- Uncompiled helper only. Not a formalization of the official H2. -/
namespace BlockSwitchArithmeticDraft

theorem eq_of_small_residue {m d c : ℕ}
    (hd : d < m) (hc : c < m) (h : d % m = c % m) : d = c := by
  simpa only [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hc] using h

theorem positive_certificate_contradiction {x b : ℚ}
    (hx : 0 ≤ x) (hb : b < 0) (hxb : x ≤ b) : False := by
  linarith

theorem weighted_row_sum {ι : Type*} [Fintype ι]
    (L R w : ι → ℚ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, L i ≤ R i) :
    (∑ i, w i * L i) ≤ ∑ i, w i * R i := by
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))

end BlockSwitchArithmeticDraft
