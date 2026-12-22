import OfficialD242772AfterP370203
import ThirdG9EvenWideValidP371300
import ThirdG9OddWideValid1444
import ThirdG9MixedValid1702

namespace RectangularH3.Backwards107

/-- Fixed native P38 and all three exact wide G9 cuts. This module
requires the actual verified native predecessor, not the thin data
scope or a caller-supplied root equivalence. -/
abbrev scopeAfterP38AllWideG91818 :=
  afterHit (afterHit (afterHit scopeAfterG29D2Both0203 thirdG9EvenWideHitP371300)
     thirdG9OddWideHit1444) thirdG9MixedHit1702

theorem official_after_p38_all_wide_g9_1818 :
    H3Exact ↔ Ends scopeAfterP38AllWideG91818 :=
  official_after_g29_and_d2_both_0203.trans
    (all_iff_ends.symm.trans
      ((afterHit_iff valid_third_g9_even_wide_p37_1300).trans
        ((afterHit_iff valid_third_g9_odd_wide1444).trans
          ((afterHit_iff valid_third_g9_mixed1702).trans all_iff_ends))))

end RectangularH3.Backwards107
