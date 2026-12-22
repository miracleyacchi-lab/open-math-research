import ThirdOfficialAfterMatchingPencil
import MidSpareCritical
namespace RectangularH3.Backwards107
def thirdSpareOwnerHitNext : Scope :=
  fun a b c => c=a+b+1 ∧
    (Packet.Multi.Spare.Slice a b c (expected a b c) ∨
      Packet.Multi.Spare.Slice b a c (expected a b c))
theorem thirdSpareOwnerValid_next : Valid thirdSpareOwnerHitNext := by
  intro a b c hs hh
  exact Packet.Multi.Spare.grid_slice hs hh.2
theorem official_after_pencil_and_spare_owner_next :
    H3Exact ↔ Ends (afterHit
      (afterHit (afterHit (afterHit full finiteNegative387HitNext) thirdMatchingResidueHitNext)
        thirdPencilHitNext) thirdSpareOwnerHitNext) :=
  official_after_387_matching_pencil_ends_next.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdSpareOwnerValid_next)).trans all_iff_ends)
#print axioms official_after_pencil_and_spare_owner_next
end RectangularH3.Backwards107
