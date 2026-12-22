import FirstAxis469Grid2033
import FirstAxis469P4Live1949
import FirstAxis447CutPureRoster1858

namespace RectangularH3.Backwards107

def firstAxis469Hit2033 : Scope := fun a b c => (a,b,c)=(4,6,9)

theorem valid_first_axis_469_2033 : Valid firstAxis469Hit2033 := by
  intro a b c _ h
  obtain ⟨ha,hbc⟩ := Prod.mk.inj h
  obtain ⟨hb,hc⟩ := Prod.mk.inj hbc
  subst a; subst b; subst c
  change GridSpan 4 6 9 (expected 4 6 9)
  rw [show expected 4 6 9 = 13 by decide +kernel]
  exact FirstAxis469.grid_4_6_9_2033

abbrev scopeAfterFirstAxis4692033 := afterHit scopeAfterFirstAxis4471858 firstAxis469Hit2033

theorem official_after_first_axis_469_2033 : H3Exact ↔ Ends scopeAfterFirstAxis4692033 :=
  official_after_first_axis_447_1858.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_first_axis_469_2033)).trans all_iff_ends)

theorem first_axis_469_nonempty_cut2033 :
    Strict 4 6 9 ∧ scopeAfterFirstAxis4471858 4 6 9 ∧
      Cap scopeAfterFirstAxis4471858 4 6 9 ∧ ¬scopeAfterFirstAxis4692033 4 6 9 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_469_p4_live1949
  exact ⟨hs,hp,hc,fun h => h.2.2 rfl⟩

#print axioms official_after_first_axis_469_2033
#print axioms first_axis_469_nonempty_cut2033
end RectangularH3.Backwards107
