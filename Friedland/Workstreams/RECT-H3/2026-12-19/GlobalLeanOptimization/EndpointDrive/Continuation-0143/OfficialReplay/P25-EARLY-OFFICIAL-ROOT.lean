import EvenSmallShortCut0058
import EvenTwoValid0143
import FirstAxis41418P240143

namespace RectangularH3.Backwards107

abbrev scopeAfterEvenOwnerTwoAlt0143 := afterHit scopeAfterEvenSmallShort0058 evenOwnerTwoAltHit0143

theorem official_after_even_owner_two_alt0143 : H3Exact ↔ Ends scopeAfterEvenOwnerTwoAlt0143 :=
  official_after_even_small_short0058.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_even_owner_two_alt0143)).trans all_iff_ends)

theorem even_owner_two_alt_nonempty0143 :
    Strict 4 14 18 ∧ scopeAfterEvenSmallShort0058 4 14 18 ∧
      Cap scopeAfterEvenSmallShort0058 4 14 18 ∧ ¬scopeAfterEvenOwnerTwoAlt0143 4 14 18 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_41418_p24_live0143
  exact ⟨hs,hp,hc,fun h => h.2.2 ⟨2,7,by decide,by decide,rfl,rfl,rfl,by decide⟩⟩

#print axioms official_after_even_owner_two_alt0143
#print axioms even_owner_two_alt_nonempty0143
end RectangularH3.Backwards107
