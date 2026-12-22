import ThirdWingG9PurePart0
import ThirdWingG9PurePart1
import ThirdWingG9PurePart2
import OfficialAfterArchiveWingConstructiveNext
namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingG9PureHit2305 : Scope := fun a b c =>
  c=a+b+1 ∧ ((a=14 ∧ b=51) ∨ (a=15 ∧ b=38) ∨ (a=17 ∧ b=49) ∨ (a=18 ∧ b=40) ∨ (a=19 ∧ b=23) ∨ (a=19 ∧ b=61) ∨ (a=22 ∧ b=27) ∨ (a=23 ∧ b=52) ∨ (a=24 ∧ b=46))

theorem valid_third_wing_g9_pure_2305 : Valid thirdWingG9PureHit2305 := by
  intro a b c hs h
  rcases h with ⟨rfl, h⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact wing_g9_14_51_actual
  · exact wing_g9_15_38_actual
  · exact wing_g9_17_49_actual
  · exact wing_g9_18_40_actual
  · exact wing_g9_19_23_actual
  · exact wing_g9_19_61_actual
  · exact wing_g9_22_27_actual
  · exact wing_g9_23_52_actual
  · exact wing_g9_24_46_actual

theorem official_after_third_wing_g9_pure_ends_2305 :
    H3Exact ↔ Ends (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit (afterHit
      (afterHit (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext)
        thirdMatchingResidueHitNext) thirdPencilHitNext) thirdSpareOwnerHitNext)
        sixOneActualHit) thirdG9PureHitNext) thirdArchiveBinaryHitNext)
        thirdWideNonFourHitNext) thirdDirectFourHitNext) thirdAllFourHitNext) thirdArchiveOutsideHitNext) archiveWingConstructiveHitNext) thirdWingG9PureHit2305) :=
  official_after_archive_wing_constructive_ends_next.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_g9_pure_2305)).trans all_iff_ends)
#print axioms valid_third_wing_g9_pure_2305
#print axioms official_after_third_wing_g9_pure_ends_2305
end RectangularH3.Backwards107
