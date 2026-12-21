import OfficialOddPencil2320
import BandPlateau2342

namespace RectangularH3.Backwards107

abbrev scopeAfterFixedBandP302342 :=
  afterHit scopeAfterOddPencil2320 fixedBandHit2342

theorem official_after_fixed_band_p30_2342 :
    H3Exact ↔ Ends scopeAfterFixedBandP302342 :=
  official_after_odd_pencil_2320.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_fixed_band_2342)).trans all_iff_ends)

#print axioms official_after_fixed_band_p30_2342
end RectangularH3.Backwards107
