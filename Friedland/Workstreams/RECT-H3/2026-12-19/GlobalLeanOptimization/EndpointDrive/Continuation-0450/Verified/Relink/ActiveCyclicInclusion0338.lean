import CyclicShiftNativeGate0338
import EarlyActiveGate0338

namespace RectangularH3.Backwards107
open EarlyTransport46

/-- The arbitrary active-permutation region really contains the fixed
cyclic route in the strict problem domain. -/
theorem cyclic_hit_implies_active_hit0338 {a b c : ℕ} (hs : Strict a b c) :
    cyclicShiftNativeHit0338 a b c → activePermutationHit0338 a b c := by
  rintro ⟨M,h⟩
  unfold activePermutationHit0338 ActivePermutationGate0338
  refine ⟨M,thirdRotate102 a,h.total,third_rotate_legal102 hs.first,?_,
    fun g => (h.room g).le,h.ct,h.full,?_,h.slot,h.delivery⟩
  · intro i
    have hf := h.full (finRotate a i)
    rw [Equiv.symm_apply_apply] at hf
    have hm := h.room (finRotate a i)
    unfold activeWidth0338
    omega
  · intro g
    exact h.size g ((thirdRotate102 a).symm g)

#print axioms cyclic_hit_implies_active_hit0338
end RectangularH3.Backwards107
