import HigherStaticLiteral2018
import CumulativeFixedLive1920

namespace RectangularH3.Backwards107

private theorem keep_fixed_after_static_2018 {a b c : Nat}
    (h : bothCheckedCuts1920 a b c ∧ Cap bothCheckedCuts1920 a b c)
    (hn : ¬higherStaticBudgetHit2018 a b c) :
    scopeAfterHigherStaticBudget2018 a b c ∧ Cap scopeAfterHigherStaticBudget2018 a b c :=
  ⟨⟨h.1,h.2,hn⟩,fun hu hp => h.2 hu hp.1⟩

theorem band_live_after_static_2018 :
    scopeAfterHigherStaticBudget2018 13 13 95 ∧ Cap scopeAfterHigherStaticBudget2018 13 13 95 :=
  keep_fixed_after_static_2018 band_live_after_both_1920 not_new_band_hit_2018

theorem d8_live_after_static_2018 :
    scopeAfterHigherStaticBudget2018 13 38 375 ∧ Cap scopeAfterHigherStaticBudget2018 13 38 375 :=
  keep_fixed_after_static_2018 d8_live_after_both_1920 not_new_d8_hit_2018

theorem g29_live_after_static_2018 :
    scopeAfterHigherStaticBudget2018 25 47 75 ∧ Cap scopeAfterHigherStaticBudget2018 25 47 75 :=
  keep_fixed_after_static_2018 g29_live_after_both_1920 not_new_g29_hit_2018

theorem three_fixed_goals_of_static_ends_2018 (h : Ends scopeAfterHigherStaticBudget2018) :
    GridSpan 13 13 95 135 ∧ GridSpan 13 38 375 437 ∧ GridSpan 25 47 75 608 := by
  exact ⟨
    h 13 13 95 (by constructor <;> decide) band_live_after_static_2018.1 band_live_after_static_2018.2,
    h 13 38 375 (by constructor <;> decide) d8_live_after_static_2018.1 d8_live_after_static_2018.2,
    h 25 47 75 (by constructor <;> decide) g29_live_after_static_2018.1 g29_live_after_static_2018.2⟩

#print axioms band_live_after_static_2018
#print axioms d8_live_after_static_2018
#print axioms g29_live_after_static_2018
#print axioms three_fixed_goals_of_static_ends_2018
end RectangularH3.Backwards107
