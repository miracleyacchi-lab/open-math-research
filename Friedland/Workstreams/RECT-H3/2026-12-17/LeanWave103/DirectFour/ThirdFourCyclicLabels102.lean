import ThirdFourFiniteDelivery102
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Nat.ModEq

namespace RectangularH3.EarlyTransport46

/-- Convert finite modular shifts to the packer's existing cyclic owner
permutations, preserving actual labels and the wraparound edge. -/
theorem third_four_shift_eq_cycle102 {a : Nat} (g : Fin a) (j : Nat) :
    thirdFourShift102 g j = finCycle ⟨j%a,Nat.mod_lt _ g.pos⟩ g := by
  apply Fin.ext
  rw [finCycle_apply,Fin.add_def]
  change (g.val+j)%a = (g.val+j%a)%a
  exact (Nat.add_mod_mod _ _ _).symm

theorem third_four_shift_one102 {a : Nat} (ha : 4≤a) (g : Fin a) :
    thirdFourShift102 g 1=finRotate a g := by
  have h1 : (1:Nat)<a := by omega
  rw [finRotate_apply]
  apply Fin.ext
  rw [Fin.add_def]
  change (g.val+1)%a=(g.val+1%a)%a
  rw [Nat.mod_eq_of_lt h1]

theorem third_four_shift_inj102 {a : Nat} (g : Fin a) {i j : Nat}
    (hi : i<a) (hj : j<a) (h : thirdFourShift102 g i=thirdFourShift102 g j) :
    i=j := by
  have he := congrArg Fin.val h
  change (g.val+i)%a=(g.val+j)%a at he
  have hmod : i ≡ j [MOD a] := Nat.ModEq.add_left_cancel' g.val he
  change i%a=j%a at hmod
  simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using hmod

theorem third_four_shift_zero102 {a : Nat} (g : Fin a) :
    thirdFourShift102 g 0=g := by
  apply Fin.ext
  change (g.val+0)%a=g.val
  simp [Nat.mod_eq_of_lt g.isLt]

theorem third_four_shift_succ102 {a : Nat} (ha : 4≤a) (g : Fin a) (j : Nat) :
    thirdFourShift102 g (j+1)=finRotate a (thirdFourShift102 g j) := by
  rw [←third_four_shift_one102 ha]
  apply Fin.ext
  change (g.val+(j+1))%a=((g.val+j)%a+1)%a
  rw [←Nat.add_assoc,Nat.mod_add_mod]

/-- i→i+3 is a permitted partial edge in the literal full-owner chart. -/
theorem third_four_partial_legal102 {a : Nat} (ha : 4≤a) (g : Fin a) :
    thirdFourShift102 g 3 ≠ g ∧ thirdFourShift102 g 3 ≠ finRotate a g := by
  constructor
  · intro h
    have hh := h.trans (third_four_shift_zero102 g).symm
    exact (by decide : (3:Nat)≠0) (third_four_shift_inj102 g (by omega) (by omega) hh)
  · intro h
    have hh := h.trans (third_four_shift_one102 ha g).symm
    exact (by decide : (3:Nat)≠1) (third_four_shift_inj102 g (by omega) (by omega) hh)

#print axioms third_four_shift_eq_cycle102
#print axioms third_four_shift_succ102
#print axioms third_four_partial_legal102
end RectangularH3.EarlyTransport46
