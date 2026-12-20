import ParametricPaperOrderProbe
import CenteredDivisibleReduce

namespace RectangularH3.Backwards107.Parametric

abbrev largeFirstOuterCut (a : Nat) : Nat := if a < 100 then 400*a else 100*a

theorem instant_largeFirst_of_actual_routes {tail : ℕ → ℕ → Prop} {P : Scope}
    (hThousand : ∀ {a b c : ℕ}, Late tail P a b c → 1000≤a → Goal a b c)
    (hHall : ∀ {a b c : ℕ}, Late tail P a b c → 48≤a → a<1000 →
      4*a≤b → 3*(c-L a b)≤b → Goal a b c)
    (hMixed : ∀ {a b c : ℕ}, Late tail P a b c → 48≤a → a<1000 →
      largeFirstOuterCut a≤b → b<3*(c-L a b) → Goal a b c)
    (hBounded : ∀ {a b c : ℕ}, Late tail P a b c → 48≤a → a<1000 →
      b<largeFirstOuterCut a → ¬ (4*a≤b ∧ 3*(c-L a b)≤b) → Goal a b c)
    {a b c : ℕ} (h : Late tail P a b c) (ha : 48≤a) : Goal a b c := by
  by_cases hd : a∣expected a b c ∨ b∣expected a b c
  · have hl := h.gap
    exact RectangularH3.Centered.grid_without_masks_if_divisible h.toNeed.strict (by omega) hd
  by_cases h1000 : 1000≤a
  · exact hThousand h h1000
  have ha1000 : a<1000 := Nat.lt_of_not_ge h1000
  by_cases hnear : 4*a≤b ∧ 3*(c-L a b)≤b
  · exact hHall h ha ha1000 hnear.1 hnear.2
  by_cases hwide : largeFirstOuterCut a≤b
  · have h4 : 4*a≤b := by
      unfold largeFirstOuterCut at hwide
      split at hwide <;> omega
    have hu : b<3*(c-L a b) := Nat.lt_of_not_ge (fun hn => hnear ⟨h4,hn⟩)
    exact hMixed h ha ha1000 hwide hu
  · exact hBounded h ha ha1000 (Nat.lt_of_not_ge hwide) hnear

#print axioms instant_largeFirst_of_actual_routes
end RectangularH3.Backwards107.Parametric
