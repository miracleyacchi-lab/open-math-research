import OddSlack
import OddBudget

/-! Exact remaining obligation in the second normal-dimension layer
after the checked even and odd slack families. This is a reduction,
not a claim that its right-hand side has been proved. -/
namespace RectangularH3.Four
open Gale

def NeedsOddSecond (a b c : ℕ) : Prop :=
  6 < b ∧ ∃ m, a+b=2*m+1 ∧ (a=4 ∨ (expected a b c-c)*(m-1)<c)

theorem second_iff_remaining :
    (∀ a b c, Strict a b c → deficit a b c = L a b+2 →
      GridSpan a b c (expected a b c)) ↔
    (∀ a b c, Strict a b c → deficit a b c = L a b+2 → NeedsOddSecond a b c →
      GridSpan a b c (expected a b c)) := by
  constructor
  · exact fun h a b c hs hE _ => h a b c hs hE
  · intro h a b c hs hE
    by_cases hb : b ≤ 6
    · exact grid_through_six a b c hs hb
    rcases Nat.even_or_odd (a+b) with he|⟨m,hm⟩
    · exact even_grid hs hE he
    by_cases ha : a=4
    · exact h a b c hs hE ⟨by omega,m,hm,Or.inl ha⟩
    by_cases hc : c ≤ (expected a b c-c)*(m-1)
    · exact odd_slack_grid hs (by have := hs.first; omega) hE hm hc
    · exact h a b c hs hE ⟨by omega,m,hm,Or.inr (lt_of_not_ge hc)⟩

theorem positive_shortfall (h : Strict a b c) (hE : deficit a b c = L a b+2)
    {m : ℕ} (hm : a+b=2*m+1) (hc : (expected a b c-c)*(m-1)<c) :
    ∃ k : ℕ, 0 < k ∧ 2*k ≤ expected a b c-c ∧
      c = (expected a b c-c)*(m-1)+k := by
  exact (exactly_shared_needed h hE hm).resolve_left (not_le_of_gt hc)

#print axioms second_iff_remaining
#print axioms positive_shortfall
end RectangularH3.Four
