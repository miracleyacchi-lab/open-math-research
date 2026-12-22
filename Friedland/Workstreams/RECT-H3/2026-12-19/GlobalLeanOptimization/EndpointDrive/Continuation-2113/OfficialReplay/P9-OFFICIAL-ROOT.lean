import FirstAxis556Grid2113
import FirstAxis556P8Live2113

namespace RectangularH3.Backwards107

def firstAxis556Hit2113 : Scope := fun a b c => (a,b,c)=(5,5,6)

theorem valid_first_axis_556_2113 : Valid firstAxis556Hit2113 := by
  intro a b c _ h
  obtain ⟨ha,hbc⟩ := Prod.mk.inj h
  obtain ⟨hb,hc⟩ := Prod.mk.inj hbc
  subst a; subst b; subst c
  change GridSpan 5 5 6 (expected 5 5 6)
  rw [show expected 5 5 6 = 11 by decide +kernel]
  exact FirstAxis556.grid_5_5_6_2113

abbrev scopeAfterFirstAxis5562113 := afterHit scopeAfterEvenT2Shift2113 firstAxis556Hit2113

theorem official_after_first_axis_556_2113 : H3Exact ↔ Ends scopeAfterFirstAxis5562113 :=
  official_after_even_t2_shift2113.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_first_axis_556_2113)).trans all_iff_ends)

theorem first_axis_556_nonempty_cut2113 :
    Strict 5 5 6 ∧ scopeAfterEvenT2Shift2113 5 5 6 ∧
      Cap scopeAfterEvenT2Shift2113 5 5 6 ∧ ¬scopeAfterFirstAxis5562113 5 5 6 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_556_p8_live2113
  exact ⟨hs,hp,hc,fun h => h.2.2 rfl⟩

#print axioms official_after_first_axis_556_2113
#print axioms first_axis_556_nonempty_cut2113
end RectangularH3.Backwards107
