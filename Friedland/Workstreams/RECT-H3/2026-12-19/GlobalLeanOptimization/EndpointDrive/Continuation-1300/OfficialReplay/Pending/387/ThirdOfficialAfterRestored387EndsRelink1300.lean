import P38ScopeInterfaceRelink1237
import ThirdHistoricalNegative387ClosedRelink1300

namespace RectangularH3.Backwards107
open RectangularH3.ThirdGapRecovered EarlyTransport46

def finiteNegative387HitNext : Scope :=
  fun a b c => c = a+b+1 ∧ (a,b) ∈ historicalNegative

theorem valid_finite_negative_387_next : Valid finiteNegative387HitNext := by
  rintro a b c _ ⟨rfl,hab⟩
  exact historical_negative_387_closed hab

theorem all_after_finite_negative_387_next {P : Scope} :
    All P ↔ All (afterHit P finiteNegative387HitNext) :=
  afterHit_iff valid_finite_negative_387_next

theorem official_after_finite_negative_387_ends_next :
    H3Exact ↔ Ends (afterHit full finiteNegative387HitNext) :=
  official_iff_ends.trans ((all_iff_ends.symm.trans
    all_after_finite_negative_387_next).trans all_iff_ends)

end RectangularH3.Backwards107
