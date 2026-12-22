import EvenSmallShortCut0058
import EvenTwoValid0143

namespace RectangularH3.Backwards107

abbrev scopeAfterEvenOwnerTwoAlt0143 := afterHit scopeAfterEvenSmallShort0058 evenOwnerTwoAltHit0143

theorem official_after_even_owner_two_alt0143 : H3Exact ↔ Ends scopeAfterEvenOwnerTwoAlt0143 :=
  official_after_even_small_short0058.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_even_owner_two_alt0143)).trans all_iff_ends)

#print axioms official_after_even_owner_two_alt0143
end RectangularH3.Backwards107
