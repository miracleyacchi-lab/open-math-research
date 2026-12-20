import PaperRowsLiteralInterface126
import SixOneActualCriticalGrid
namespace RectangularH3.Backwards107

def PaperFirstAxesWithoutSixOne (P : Scope) : Prop :=
  ∀ {a b c}, Need P a b c → a ≤ 12 → L a b + 5 ≤ c →
    ¬ (a=6 ∧ 27≤b ∧ deficit a b c=2*b+1) → Goal a b c

theorem firstAxes_iff_withoutSixOne {P : Scope} :
    (∀ {a b c}, Need P a b c → a ≤ 12 → L a b + 5 ≤ c → Goal a b c) ↔
    PaperFirstAxesWithoutSixOne P := by
  constructor
  · intro h a b c hn ha hc _
    exact h hn ha hc
  · intro h a b c hn ha hc
    by_cases hh : a=6 ∧ 27≤b ∧ deficit a b c=2*b+1
    · obtain ⟨rfl,hb,hE⟩ := hh
      exact FirstAxes.SixOne.actualSixOne_critical_grid hb hE
    · exact h hn ha hc hh

theorem paperRows_of_withoutSixOne {P : Scope}
    (first : PaperFirstAxesWithoutSixOne P)
    (other : (∀ {a b c}, Need P a b c → a ≤ 12 → L a b + 5 ≤ c → Goal a b c) → PaperRows P) :
    PaperRows P :=
  other (firstAxes_iff_withoutSixOne.mpr first)
end RectangularH3.Backwards107
