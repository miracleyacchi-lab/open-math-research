import ThirdCyclicShiftPlan102
import ThirdShiftCapacity102
import EarlyPureNumericGrid102

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem grid_of_outer_shift_budget2033 {a b c r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (ha : 4≤a) (M : Fin a → ℕ) (hR : (∑ i,M i)=r) (d : Fin a → J) (w : J → ℕ)
    (hpacket : ∀ i,w (d i)+1≤M i) (bm : ∀ g,M g≤b)
    (ct : ∀ g,M g+M ((finRotate a).symm g)<c)
    (full : ∀ g,b≤M g+M ((finRotate a).symm g))
    (hwidth : ∀ i,w (d i)=M i+M (finRotate a i)-b)
    (hsize : ∀ g j,2*w j+1≤c-(M g+M ((finRotate a).symm g)))
    (hslot : ∀ g,
      let i := (thirdRotate102 a).symm g
      let t := c-(M g+M ((finRotate a).symm g))
      (w (d i)+1)*((M i+t-1)/t)≤b-M g)
    (hx : ∀ g,
      let i := (thirdRotate102 a).symm g
      let t := c-(M g+M ((finRotate a).symm g))
      (((b-M g)*t : ℕ):ℤ)-((r-M g-M ((finRotate a).symm g) : ℕ):ℤ) ≤
        ((w (d i)*M i : ℕ):ℤ)) : GridSpan a b c r := by
  let ρ := thirdRotate102 a
  apply grid_of_canonical_pure_physical_plan101 (by omega) M (roster_of_count102 M hR)
    d (thirdShiftQuota102 ρ M d) w (fun j => thirdCyclicShiftPlan102 ha M d w hpacket j) bm ct full
  · intro i
    have hf : b≤M i+M (finRotate a i) := by
      simpa only [Equiv.symm_apply_apply,Nat.add_comm] using full (finRotate a i)
    rw [hwidth]
    have hm := bm (finRotate a i)
    omega
  · exact hsize
  · intro g
    have ht : 0<c-(M g+M ((finRotate a).symm g)) := Nat.sub_pos_of_lt (ct g)
    rw [third_shift_weighted_slot102 ρ M d w g ht]
    exact hslot g
  · intro g
    rw [hR,third_shift_weighted_delivery102 ρ M d w g]
    exact hx g

#print axioms grid_of_outer_shift_budget2033
end RectangularH3.EarlyTransport46
