import ActiveShiftCutP280338
import Band91LiveP280338
import ActiveGateSlotBound0338
namespace RectangularH3.Backwards107

theorem band91_live_p29_0338 :
    Strict 13 13 91 ∧ scopeAfterActiveShift0338 13 13 91 ∧
      Cap scopeAfterActiveShift0338 13 13 91 := by
  obtain ⟨hs,hp,hc⟩:=band91_live_p28_0338
  have hn : ¬activePermutationHit0338 13 13 91 := by
    apply not_active_shift_of_density0338
    rw [show expected 13 13 91=134 by decide]
    decide
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hnext=>hc hu hnext.1⟩

#print axioms band91_live_p29_0338
end RectangularH3.Backwards107
