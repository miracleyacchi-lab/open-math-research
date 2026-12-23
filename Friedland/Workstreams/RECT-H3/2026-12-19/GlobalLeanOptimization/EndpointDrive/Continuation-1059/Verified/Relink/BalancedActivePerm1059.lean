import PureCanonicalPacket1059
import BalancedShiftPlan1059
import OuterShiftBudget2033

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- One physical donor goes intact to each receiver of an arbitrary legal
permutation. Only its actually used width class is constrained at that
receiver; all tangent points are supplied by the existing active packet
construction. -/
theorem grid_of_balanced_permutation1059 {a b c r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (ha : 3≤a) (M : Fin a → ℕ) (hR : (∑ i,M i)=r)
    (d : Fin a → J) (w : J → ℕ) (ρ : Fin a ≃ Fin a)
    (hLeg : ∀ i,i≠ρ i ∧ finRotate a i≠ρ i)
    (hpacket : ∀ i,w (d i)+1≤M i) (bm : ∀ g,M g≤b)
    (ct : ∀ g,M g+M ((finRotate a).symm g)<c)
    (full : ∀ g,b≤M g+M ((finRotate a).symm g))
    (hwidth : ∀ i,w (d i)=M i+M (finRotate a i)-b)
    (hsize : ∀ g, M (ρ.symm g) ≤
      (M (ρ.symm g)/(w (d (ρ.symm g))+1))*(c-(M g+M ((finRotate a).symm g))))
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
  let plan := balancedShiftPhysicalPlan1059 ρ M d (fun j => w j+1)
    (fun i g => i≠g ∧ finRotate a i≠g) hLeg (fun _ => Nat.succ_pos _) hpacket
  apply grid_of_canonical_pure_physical_plan_packet1059 ha M (roster_of_count102 M hR)
    d Q w plan bm ct full
  · intro i
    have hf : b≤M i+M (finRotate a i) := by
      simpa only [Equiv.symm_apply_apply,Nat.add_comm] using full (finRotate a i)
    rw [hwidth]
    have hm := bm (finRotate a i)
    omega
  · intro g j k hk
    change ρ k.1.val = g at hk
    subst g
    have hc := hsize (ρ k.1.val)
    rw [ρ.symm_apply_apply] at hc
    have hc' : M k.1.val ≤
        (M k.1.val/(w j+1))*(c-(M (ρ k.1.val)+M ((finRotate a).symm (ρ k.1.val)))) := by
      simpa only [k.1.property] using hc
    exact (balanced_packet_bound1059 (Nat.succ_pos _) (by
      simpa only [k.1.property] using hpacket k.1.val) hc' k.2).2
  · intro g
    have ht : 0<c-(M g+M ((finRotate a).symm g)) := Nat.sub_pos_of_lt (ct g)
    rw [third_shift_weighted_slot102 ρ M d w g ht]
    exact hslot g
  · intro g
    rw [hR,third_shift_weighted_delivery102 ρ M d w]
    exact hx g

#print axioms grid_of_balanced_permutation1059
end RectangularH3.EarlyTransport46
