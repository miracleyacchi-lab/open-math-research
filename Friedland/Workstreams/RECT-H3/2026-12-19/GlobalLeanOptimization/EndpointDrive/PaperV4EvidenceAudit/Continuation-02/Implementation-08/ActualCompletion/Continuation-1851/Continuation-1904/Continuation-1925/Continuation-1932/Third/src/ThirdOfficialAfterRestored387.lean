import Reuse107
import ThirdHistoricalNegative387RestoredClosed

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

theorem all_after_finite_negative_387_cells_next {P : Scope} (m : Middle) :
    All P ↔ OpenCells (afterHit P finiteNegative387HitNext) :=
  all_after_finite_negative_387_next.trans ⟨cells_of_all, all_of_cells m⟩

theorem official_after_finite_negative_387_cells_next (m : Middle) :
    Reference.H3 ↔ OpenCells (afterHit full finiteNegative387HitNext) := by
  rw [Reference.strict_literal, official_iff_ends, ← all_iff_ends]
  exact all_after_finite_negative_387_cells_next m

end RectangularH3.Backwards107
