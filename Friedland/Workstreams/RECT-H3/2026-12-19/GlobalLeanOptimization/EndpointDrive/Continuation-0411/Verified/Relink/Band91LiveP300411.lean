import GroupedShiftCutP290411
import Band91LiveP290338
import Band91GroupedRoom0411
import Band91GroupedRemaining0411
namespace RectangularH3.Backwards107

theorem not_band91_grouped0411 : ¬activeGroupedHit0411 13 13 91 := by
  intro h
  change ActiveGroupedGate0411 13 13 (91) (expected 13 13 91) at h
  rw [show expected 13 13 91=134 by decide] at h
  obtain ⟨M,n,d,A,h⟩:=h
  exact grouped_band91_impossible_of_le11_0411 h (band91_grouped_room0411 M d A h)

theorem band91_live_p30_0411 :
    Strict 13 13 91 ∧ scopeAfterGroupedShift0411 13 13 91 ∧
       Cap scopeAfterGroupedShift0411 13 13 91 := by
  obtain ⟨hs,hp,hc⟩:=band91_live_p29_0338
  exact ⟨hs,⟨hp,hc,not_band91_grouped0411⟩,fun hu hnext=>hc hu hnext.1⟩

#print axioms not_band91_grouped0411
#print axioms band91_live_p30_0411
end RectangularH3.Backwards107
