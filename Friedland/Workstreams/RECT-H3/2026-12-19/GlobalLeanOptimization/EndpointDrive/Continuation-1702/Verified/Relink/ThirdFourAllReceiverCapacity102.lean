import ThirdCyclicShiftPlan102
import ThirdShiftCapacity102
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem third_four_all_receiver_capacity102 {a m : Nat} {J : Type}
    [DecidableEq J] [Fintype J]
    (ha : 6≤a) (hm : 9≤m) (hwide : 7≤a ∨ 13≤m)
    (M : Fin a → Nat) (d : Fin a → J) (w : J → Nat)
    (W K : Fin a → Nat) (X : Fin a → Int)
    (hw : ∀ j, w j≤2)
    (hM : ∀ i, m≤M i ∧ M i≤m+1)
    (hW : ∀ g, a-1≤W g) (hK : ∀ g, m-2≤K g)
    (hdel : ∀ i, X (thirdRotate102 a i) ≤ ((M i*w (d i) : Nat) : Int)) :
    let Q := thirdShiftQuota102 (thirdRotate102 a) M d
    (∀ g j, 2*w j+1≤W g) ∧
    (∀ g, (∑ j, (w j+1)*((Q j g+W g-1)/W g)) ≤ K g) ∧
    (∀ g, X g ≤ ((∑ j, w j*Q j g : Nat) : Int)) ∧
    Nonempty (∀ j, PhysicalPacketPlan96 (fun i : {i : Fin a // d i=j} => M i.val)
      (Q j) (w j+1) (fun i g => i.val≠g ∧ finRotate a i.val≠g)) := by
  intro Q
  let ρ := thirdRotate102 a
  refine ⟨?_,?_,?_,?_⟩
  · intro g j
    have hj := hw j
    have hg := hW g
    omega
  · intro g
    have he : 0<W g := by have h := hW g; omega
    change (∑ j, (w j+1)*((thirdShiftQuota102 ρ M d j g+W g-1)/W g)) ≤ K g
    rw [third_shift_weighted_slot102 ρ M d w g he]
    have hg := hW g
    rcases hwide with ha'|hm'
    · exact directFour_load_six_slots102 hm (hM (ρ.symm g)).2 (hK g) (by omega)
        (hw (d (ρ.symm g)))
    · exact directFour_load_five_slots102 hm' (hM (ρ.symm g)).2 (hK g) (by omega)
        (hw (d (ρ.symm g)))
  · intro g
    change X g ≤ ((∑ j, w j*thirdShiftQuota102 ρ M d j g : Nat) : Int)
    rw [third_shift_weighted_delivery102 ρ M d w g]
    have hh := hdel (ρ.symm g)
    change X (ρ (ρ.symm g)) ≤ ((M (ρ.symm g)*w (d (ρ.symm g)) : Nat) : Int) at hh
    rw [ρ.apply_symm_apply, Nat.mul_comm] at hh
    exact hh
  · exact ⟨thirdCyclicShiftPlan102 (by omega) M d w (fun i => by
      have hh := hw (d i)
      have hm' := (hM i).1
      omega)⟩

#print axioms third_four_all_receiver_capacity102
end RectangularH3.EarlyTransport46
