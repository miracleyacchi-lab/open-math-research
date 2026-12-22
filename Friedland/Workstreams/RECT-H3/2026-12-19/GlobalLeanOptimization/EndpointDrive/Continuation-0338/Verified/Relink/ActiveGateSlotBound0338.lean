import CyclicGateSlotBound0338
import EarlyActiveGate0338

namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

theorem active_native_slot_budget0338 {a b c r : ℕ}
    (H : ActivePermutationGate0338 a b c r) : 3*r+a≤2*(a*b) := by
  obtain ⟨M,ρ,hR,hleg,hp,hm,ht,hfull,hs,hslot,hx⟩ := H
  have hpos : ∀ i,0<M i := by
    intro i
    have h := hp i
    omega
  exact permutation_native_slot_budget0338 (M:=M) ρ hR hm hpos ht hfull hslot

theorem not_active_shift_of_density0338 {a b c : ℕ}
    (hd : 2*(a*b) < 3*expected a b c+a) :
    ¬activePermutationHit0338 a b c := by
  intro h
  have hbudget := active_native_slot_budget0338 h
  omega

theorem not_active_shift_of_small_deficit0338 {a b c : ℕ}
    (ha : 9≤a) (hR : expected a b c≤a*b)
    (he : deficit a b c≤3*b) : ¬activePermutationHit0338 a b c := by
  apply not_active_shift_of_density0338
  have hab : 9*b≤a*b := Nat.mul_le_mul_right b ha
  have hsum : a*b-expected a b c+expected a b c=a*b := Nat.sub_add_cancel hR
  unfold deficit at he
  omega

#print axioms active_native_slot_budget0338
#print axioms not_active_shift_of_density0338
#print axioms not_active_shift_of_small_deficit0338
end RectangularH3.Backwards107
