import OfficialAfterThirdWingA15Third0024
import CenteredPaired25_26_80Selection
import CenteredPaired41_43_138Selection
import CenteredPaired41_58_166Selection
import CenteredPaired41_77_199Selection
import CenteredPaired42_55_161Selection
import CenteredPaired42_73_193Selection
import CenteredPaired42_74_196Selection

namespace RectangularH3.Backwards107
open EarlyTransport46 Centered.FloorRoster

def centeredSevenPairedHit0115 : Scope := fun a b c =>
  (a = 25 ∧ b = 26 ∧ c = 80) ∨
  (a = 41 ∧ b = 43 ∧ c = 138) ∨
  (a = 41 ∧ b = 58 ∧ c = 166) ∨
  (a = 41 ∧ b = 77 ∧ c = 199) ∨
  (a = 42 ∧ b = 55 ∧ c = 161) ∨
  (a = 42 ∧ b = 73 ∧ c = 193) ∨
  (a = 42 ∧ b = 74 ∧ c = 196)

theorem valid_centered_seven_paired_0115 : Valid centeredSevenPairedHit0115 := by
  intro a b c _hs h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact NewBand25_26_80.exactGrid_25_26_80_band
  · exact NewBand41_43_138.exactGrid_41_43_138_band
  · exact NewBand41_58_166.exactGrid_41_58_166_band
  · exact NewBand41_77_199.exactGrid_41_77_199_band
  · exact NewBand42_55_161.exactGrid_42_55_161_band
  · exact NewBand42_73_193.exactGrid_42_73_193_band
  · exact NewBand42_74_196.exactGrid_42_74_196_band

theorem official_after_centered_seven_paired_ends_0115 :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) thirdArchiveOutsideHitNext) archiveWingConstructiveHitNext) thirdWingG9PureHit2305) thirdWingThinA14FirstHit2329) thirdWingThinA14SecondHit2348) thirdWingThinA15FirstHit0004) thirdWingThinA15SecondHit0004) thirdWingThinA15ThirdHit0024) centeredSevenPairedHit0115) :=
  official_after_third_wing_a15_third_ends_0024.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_centered_seven_paired_0115)).trans all_iff_ends)

#print axioms valid_centered_seven_paired_0115
#print axioms official_after_centered_seven_paired_ends_0115
end RectangularH3.Backwards107
