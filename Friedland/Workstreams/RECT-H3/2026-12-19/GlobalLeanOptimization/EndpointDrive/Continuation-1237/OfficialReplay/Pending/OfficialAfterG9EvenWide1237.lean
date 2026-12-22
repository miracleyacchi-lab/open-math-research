import OfficialD2AfterG290203
import ThirdG9EvenWideValid1237

/-! Source only. Do not consume before the P37 and G9 graph union is closed
and pinned, and this module is accepted independently on the resulting union. -/
namespace RectangularH3.Backwards107

abbrev scopeAfterG9EvenWide1237 :=
  afterHit scopeAfterG29D2425660203 thirdG9EvenWideHit1237

theorem official_after_g9_even_wide_1237 :
    H3Exact ↔ Ends scopeAfterG9EvenWide1237 :=
  official_after_g29_and_d2_42566_0203.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_g9_even_wide1237)).trans all_iff_ends)

#print axioms official_after_g9_even_wide_1237

end RectangularH3.Backwards107
