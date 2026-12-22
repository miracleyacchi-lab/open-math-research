import CyclicShiftCutP270338
import Band91LiveP270338
import CyclicGateSlotBound0338
namespace RectangularH3.Backwards107

theorem not_cyclic_shift_of_density0338 {a b c : ℕ}
    (hd : 2*(a*b) < 3*expected a b c+a) :
    ¬cyclicShiftNativeHit0338 a b c := by
  rintro ⟨M,h⟩
  have hbudget := EarlyTransport46.cyclic_native_slot_budget0338 h
  omega


/-- On the high-rank small-deficit branch a≥9, the cyclic cut cannot fire. -/
theorem not_cyclic_shift_of_small_deficit0338 {a b c : ℕ}
    (ha : 9≤a) (hR : expected a b c≤a*b)
    (he : deficit a b c≤3*b) : ¬cyclicShiftNativeHit0338 a b c := by
  apply not_cyclic_shift_of_density0338
  have hab : 9*b≤a*b := Nat.mul_le_mul_right b ha
  have hsum : a*b-expected a b c+expected a b c=a*b := Nat.sub_add_cancel hR
  unfold deficit at he
  omega

theorem band91_live_p28_0338 :
    Strict 13 13 91 ∧ scopeAfterCyclicShift0338 13 13 91 ∧
      Cap scopeAfterCyclicShift0338 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_p27_0338
  have hn : ¬cyclicShiftNativeHit0338 13 13 91 := by
    apply not_cyclic_shift_of_density0338
    rw [show expected 13 13 91 = 134 by decide]
    decide
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hnext=>hc hu hnext.1⟩

#print axioms not_cyclic_shift_of_density0338
#print axioms not_cyclic_shift_of_small_deficit0338
#print axioms band91_live_p28_0338
end RectangularH3.Backwards107
