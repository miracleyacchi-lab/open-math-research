import OfficialAfterThirdDirectFour
import Lean.Elab.Tactic.Omega

namespace RectangularH3.Backwards107
open scoped Nat
open EarlyTransport46

/-- The precise residue of the two wide/direct-Four screens at c=a+b+1.
This does not discard any of the earlier filters or their plateau caps. -/
theorem third_after_wide_four_complement {a b : ℕ} (ha : 4 ≤ a) :
    (¬thirdWideNonFourHitNext a b (a+b+1) ∧
      ¬thirdDirectFourHitNext a b (a+b+1)) ↔
    ((expected a b (a+b+1) = (a*(2*b+3)) ⌈/⌉ 4) ∧
      (a=4 ∨ a=5 ∨ b≤16)) ∨
    ((expected a b (a+b+1) ≠ (a*(2*b+3)) ⌈/⌉ 4) ∧
      (a<25 ∨ b<6*a ∨ b<696)) := by
  unfold thirdWideNonFourHitNext thirdDirectFourHitNext
  simp only [true_and]
  by_cases h : expected a b (a+b+1) = (a*(2*b+3)) ⌈/⌉ 4
  · rw [h]
    simp
    omega
  · simp [h]
    omega

/-- On the third gap the short-width Archive fields cannot apply.
The wing early field already covers every eligible wing here;
the old membership predicate K is irrelevant to that particular branch. -/
theorem third_historical_exact_shape (K : Scope) {a b : ℕ} (ha : 4 ≤ a) :
    ((a=4 ∨ deficit a b (a+b+1) ≤ a+b-2+6) ∨
      (a≤12 ∧ a+b+1≤a+b-2) ∨
      ((13≤a ∧ a≤24 ∧ a≤b ∧ b≤64) ∧
        (a+b+1≤a+b-2+4 ∨ ¬K a b (deficit a b (a+b+1))))) ↔
      (a=4 ∨ deficit a b (a+b+1) ≤ a+b-2+6) ∨
        (13≤a ∧ a≤24 ∧ a≤b ∧ b≤64) := by
  have hs : ¬ (a+b+1 ≤ a+b-2) := by omega
  have hw : a+b+1 ≤ a+b-2+4 := by omega
  simp [hs, hw]

#print axioms third_after_wide_four_complement
#print axioms third_historical_exact_shape
end RectangularH3.Backwards107
