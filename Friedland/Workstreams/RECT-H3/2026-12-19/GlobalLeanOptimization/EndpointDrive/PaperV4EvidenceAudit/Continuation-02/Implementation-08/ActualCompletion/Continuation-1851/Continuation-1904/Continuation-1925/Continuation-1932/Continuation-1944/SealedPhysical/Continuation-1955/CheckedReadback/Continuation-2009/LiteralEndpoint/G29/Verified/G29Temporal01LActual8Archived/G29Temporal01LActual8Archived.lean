import G29Temporal01LActual8Core
import G29Small01Words0AllArchived

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 RectangularH3.Krylov Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- First eight moments of the exact scaled (0,1) left physical residue. -/
theorem first_eight_actual_from_archive (hFirst : checkWordRange 0 64=true) :
    actualLast8 = (exactScaled^8).mulVec actualInitial ∧
      ∀ k<8, observed8 k=moments exactScaled actualObserver actualInitial k :=
  first_eight_actual_of_row_match (temporal_action_match_from_archive hFirst)

#print axioms first_eight_actual_from_archive
end
end RectangularH3.Krylov.TemporalCompact01L
