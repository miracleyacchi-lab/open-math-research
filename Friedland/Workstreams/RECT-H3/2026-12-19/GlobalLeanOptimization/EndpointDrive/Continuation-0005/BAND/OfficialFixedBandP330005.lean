import OfficialD2FirstPressure0005
import BandPlateau2342

namespace RectangularH3.Backwards107

abbrev scopeAfterFixedBandP330005 :=
  afterHit scopeAfterD2FirstPressure0005 fixedBandHit2342

theorem official_after_fixed_band_p33_0005 :
    H3Exact ↔ Ends scopeAfterFixedBandP330005 :=
  official_after_d2_first_pressure_0005.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_fixed_band_2342)).trans all_iff_ends)

#print axioms official_after_fixed_band_p33_0005
end RectangularH3.Backwards107
