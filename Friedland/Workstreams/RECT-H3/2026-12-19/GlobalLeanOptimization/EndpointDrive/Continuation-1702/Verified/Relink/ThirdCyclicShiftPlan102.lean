import ThirdShiftPhysicalPlan102
import Mathlib.Logic.Equiv.Fin.Rotate

namespace RectangularH3.EarlyTransport46
variable {a : Nat}

def thirdRotate102 (a : Nat) : Fin a ≃ Fin a :=
  ((finRotate a).trans (finRotate a)).trans (finRotate a)

theorem third_rotate_legal102 (ha : 4 ≤ a) (i : Fin a) :
    i ≠ thirdRotate102 a i ∧ finRotate a i ≠ thirdRotate102 a i := by
  let _ : NeZero a := ⟨by omega⟩
  have hrot : thirdRotate102 a i = i + 1 + 1 + 1 := by
    simp only [thirdRotate102, Equiv.trans_apply, finRotate_apply]
  have ht : (1 : Fin a) + 1 + 1 = ⟨3, by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 2<a by omega),
      Nat.mod_eq_of_lt (show 3<a by omega)]
  have ht' : (1 : Fin a) + 1 = ⟨2, by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 2<a by omega)]
  constructor
  · intro h
    rw [hrot, add_assoc i 1 1, add_assoc i (1+1) 1] at h
    have hh := add_left_cancel (show i+0=i+(1+1+1) by simpa only [add_zero] using h)
    rw [ht] at hh
    have := congrArg Fin.val hh
    simp at this
  · intro h
    rw [hrot, finRotate_apply, add_assoc (i+1) 1 1] at h
    have hh := add_left_cancel (show (i+1)+0=(i+1)+(1+1) by simpa only [add_zero] using h)
    rw [ht'] at hh
    have := congrArg Fin.val hh
    simp at this

/-- The single-shift construction supplies the original receiver holes
`i` and `finRotate a i`, not a relabelled or weaker exclusion. -/
def thirdCyclicShiftPlan102 {J : Type} [DecidableEq J]
    (ha : 4 ≤ a) (M : Fin a → Nat) (d : Fin a → J) (w : J → Nat)
    (hM : ∀ i, w (d i)+1 ≤ M i) (j : J) :
    PhysicalPacketPlan96 (fun i : {i : Fin a // d i=j} => M i.val)
      (thirdShiftQuota102 (thirdRotate102 a) M d j) (w j+1)
      (fun i g => i.val ≠ g ∧ finRotate a i.val ≠ g) :=
  thirdShiftPhysicalPlan102 (thirdRotate102 a) M d (fun j => w j+1)
    (fun i g => i ≠ g ∧ finRotate a i ≠ g) (third_rotate_legal102 ha)
    (fun _ => Nat.succ_pos _) hM j

#print axioms third_rotate_legal102
#print axioms thirdCyclicShiftPlan102
end RectangularH3.EarlyTransport46
