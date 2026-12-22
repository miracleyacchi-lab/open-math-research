import PureCanonicalActive2253
import OuterShiftBudget2033

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- One physical donor goes intact to each receiver of an arbitrary legal
permutation. Only its actually used width class is constrained at that
receiver; all tangent points are supplied by the existing active packet
construction. -/
theorem grid_of_active_permutation0338 {a b c r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (ha : 3≤a) (M : Fin a → ℕ) (hR : (∑ i,M i)=r)
    (d : Fin a → J) (w : J → ℕ) (ρ : Fin a ≃ Fin a)
    (hLeg : ∀ i,i≠ρ i ∧ finRotate a i≠ρ i)
    (hpacket : ∀ i,w (d i)+1≤M i) (bm : ∀ g,M g≤b)
    (ct : ∀ g,M g+M ((finRotate a).symm g)<c)
    (full : ∀ g,b≤M g+M ((finRotate a).symm g))
    (hwidth : ∀ i,w (d i)=M i+M (finRotate a i)-b)
    (hsize : ∀ g,2*w (d (ρ.symm g))+1≤c-(M g+M ((finRotate a).symm g)))
    (hslot : ∀ g,
      let i := ρ.symm g
      let t := c-(M g+M ((finRotate a).symm g))
      (w (d i)+1)*((M i+t-1)/t)≤b-M g)
    (hx : ∀ g,
      let i := ρ.symm g
      let t := c-(M g+M ((finRotate a).symm g))
      (((b-M g)*t : ℕ):ℤ)-((r-M g-M ((finRotate a).symm g) : ℕ):ℤ) ≤
        ((w (d i)*M i : ℕ):ℤ)) : GridSpan a b c r := by
  let Q := thirdShiftQuota102 ρ M d
  let plan := thirdShiftPhysicalPlan102 ρ M d (fun j => w j+1)
    (fun i g => i≠g ∧ finRotate a i≠g) hLeg (fun _ => Nat.succ_pos _) hpacket
  apply grid_of_canonical_pure_physical_plan_active2253 ha M (roster_of_count102 M hR)
    d Q w plan bm ct full
  · intro i
    have hf : b≤M i+M (finRotate a i) := by
      simpa only [Equiv.symm_apply_apply,Nat.add_comm] using full (finRotate a i)
    rw [hwidth]
    have hm := bm (finRotate a i)
    omega
  · intro g j hj
    have hh : j=d (ρ.symm g) := by
      by_contra h
      change 0 < (if d (ρ.symm g)=j then M (ρ.symm g) else 0) at hj
      simp [Ne.symm h] at hj
    subst j
    exact hsize g
  · intro g
    have ht : 0<c-(M g+M ((finRotate a).symm g)) := Nat.sub_pos_of_lt (ct g)
    rw [third_shift_weighted_slot102 ρ M d w g ht]
    exact hslot g
  · intro g
    rw [hR,third_shift_weighted_delivery102 ρ M d w]
    exact hx g

#print axioms grid_of_active_permutation0338
end RectangularH3.EarlyTransport46
