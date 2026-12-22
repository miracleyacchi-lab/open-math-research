import ThirdOfficialAfterPencilSpare
import SixOneActualCriticalGrid
namespace RectangularH3.Backwards107

def sixOneActualHit : Scope :=
  fun a b c => a=6 ∧ 27≤b ∧ deficit a b c=2*b+1

theorem sixOneActualHit_valid : Valid sixOneActualHit := by
  rintro a b c _ ⟨rfl,hb,hE⟩
  exact FirstAxes.SixOne.actualSixOne_critical_grid hb hE

theorem official_after_spare_and_six_one_ends :
    H3Exact ↔ Ends (afterHit
      (afterHit (afterHit (afterHit (afterHit full finiteNegative387HitNext) thirdMatchingResidueHitNext)
        thirdPencilHitNext) thirdSpareOwnerHitNext) sixOneActualHit) :=
  official_after_pencil_and_spare_owner_next.trans
    ((all_iff_ends.symm.trans (afterHit_iff sixOneActualHit_valid)).trans all_iff_ends)
end RectangularH3.Backwards107
