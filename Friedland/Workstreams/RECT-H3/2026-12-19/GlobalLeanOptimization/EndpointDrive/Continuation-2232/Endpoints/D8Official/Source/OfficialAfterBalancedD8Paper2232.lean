import OfficialBalancedQuotas2232
import D8Plateau2232

namespace RectangularH3.Backwards107

/-- Only the original D8 width and rank-437 plateau. All earlier cuts and
their Cap tests are kept by the existing afterHit interface. -/
abbrev scopeAfterBalancedD8Paper2232 :=
  afterHit scopeAfterBalancedQuotas2232 d8PaperHit2232

theorem official_after_balanced_d8_paper_2232 :
    H3Exact ↔ Ends scopeAfterBalancedD8Paper2232 :=
  official_after_balanced_quotas_2232.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_d8_paper2232)).trans all_iff_ends)

#print axioms official_after_balanced_d8_paper_2232
end RectangularH3.Backwards107
