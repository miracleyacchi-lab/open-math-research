import ThirdOfficialAfterPencilSpare
namespace RectangularH3.Backwards107

set_option maxRecDepth 30000 in
theorem g9_13_90_outside_four_screens_next :
    ¬finiteNegative387HitNext 13 90 104 ∧ ¬thirdMatchingResidueHitNext 13 90 104 ∧
    ¬thirdPencilHitNext 13 90 104 ∧ ¬thirdSpareOwnerHitNext 13 90 104 := by
  unfold finiteNegative387HitNext thirdMatchingResidueHitNext thirdPencilHitNext thirdSpareOwnerHitNext
  unfold Packet.Multi.Spare.Slice
  decide +kernel

set_option maxRecDepth 30000 in
theorem g9_13_91_outside_four_screens_next :
    ¬finiteNegative387HitNext 13 91 105 ∧ ¬thirdMatchingResidueHitNext 13 91 105 ∧
    ¬thirdPencilHitNext 13 91 105 ∧ ¬thirdSpareOwnerHitNext 13 91 105 := by
  unfold finiteNegative387HitNext thirdMatchingResidueHitNext thirdPencilHitNext thirdSpareOwnerHitNext
  unfold Packet.Multi.Spare.Slice
  decide +kernel

#print axioms g9_13_90_outside_four_screens_next
#print axioms g9_13_91_outside_four_screens_next
end RectangularH3.Backwards107
