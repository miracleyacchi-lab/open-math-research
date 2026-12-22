import FirstAxis447Grid1858
import OfficialPureNumericRoster1858

namespace RectangularH3.Backwards107

def firstAxis447Hit1858 : Scope := fun a b c => (a,b,c) = (4,4,7)

theorem valid_first_axis_447_1858 : Valid firstAxis447Hit1858 := by
  intro a b c _ h
  obtain ⟨ha,hbc⟩ := Prod.mk.inj h
  obtain ⟨hb,hc⟩ := Prod.mk.inj hbc
  subst a; subst b; subst c
  have hr : expected 4 4 7 = 9 := by decide +kernel
  change GridSpan 4 4 7 (expected 4 4 7)
  rw [hr]
  exact FirstAxis4Local1858.grid_4_4_7_1858

abbrev scopeAfterFirstAxis4471858 :=
  afterHit scopeAfterPureNumericRoster1858 firstAxis447Hit1858

theorem official_after_first_axis_447_1858 : H3Exact ↔ Ends scopeAfterFirstAxis4471858 :=
  official_after_pure_numeric_roster_1858.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_first_axis_447_1858)).trans all_iff_ends)

#print axioms official_after_first_axis_447_1858
#check official_after_first_axis_447_1858
end RectangularH3.Backwards107
