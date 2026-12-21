import OfficialOddPencil2320
import D2Grid4x5x82342

namespace RectangularH3.Backwards107
def d2Literal458Hit2342 (a b c : ℕ) : Prop := (a,b,c)=(4,5,8)
theorem valid_d2_literal_458_2342 : Valid d2Literal458Hit2342 := by
  intro a b c _ h
  change (a,b,c)=(4,5,8) at h
  obtain ⟨ha,htail⟩ := Prod.mk.inj h
  obtain ⟨hb,hc⟩ := Prod.mk.inj htail
  subst a
  subst b
  subst c
  exact Binary.grid_4_5_8
abbrev scopeAfterD2Literal4582342 := afterHit scopeAfterOddPencil2320 d2Literal458Hit2342
theorem official_after_d2_literal_458_2342 : H3Exact ↔ Ends scopeAfterD2Literal4582342 :=
  official_after_odd_pencil_2320.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_d2_literal_458_2342)).trans all_iff_ends)
#print axioms valid_d2_literal_458_2342
#print axioms official_after_d2_literal_458_2342
end RectangularH3.Backwards107
