import X2LongIdealCarry1237
import Mathlib.Logic.Equiv.Fin.Rotate

namespace RectangularH3.X2
open Matrix

variable {k : Type*} [Field k] {m : ℕ}

/-- S sends the original column j to its rotated row, with the same fixed
nonzero weight used in all intervals. -/
def longCyclicShift1237 (e : Equiv.Perm (Fin m)) (w : Fin m → k) :
    Matrix (Fin m) (Fin m) k :=
  Matrix.of fun i j => if e j = i then w j else 0

theorem long_cyclic_mul_apply1237 (e : Equiv.Perm (Fin m)) (w x : Fin m → k) (i : Fin m) :
    (longCyclicShift1237 e w).mulVec x i = w (e.symm i) * x (e.symm i) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  trans (if e (e.symm i) = i then w (e.symm i) else 0) * x (e.symm i)
  · exact Finset.sum_eq_single (e.symm i) (by
      intro j _ hj
      have h : e j ≠ i := fun hh => hj (by simpa using congrArg e.symm hh)
      simp [longCyclicShift1237,h]) (by simp)
  · simp

theorem long_cyclic_inj1237 (e : Equiv.Perm (Fin m)) (w : Fin m → k)
    (hw : ∀ i, w i ≠ 0) : Function.Injective (longCyclicShift1237 e w).mulVec := by
  intro x y he
  funext j
  have h := congrFun he (e j)
  rw [long_cyclic_mul_apply1237,long_cyclic_mul_apply1237] at h
  simp only [Equiv.symm_apply_apply] at h
  exact mul_left_cancel₀ (hw j) h

/-- The exact tail-rotation fact in §8.27(i)–(iii), including the case in
which the input contains a W tail as well as the U part. -/
theorem long_cyclic_tail1237 (e : Equiv.Perm (Fin m)) (w : Fin m → k)
    (v : ℕ) (hv : v<m) (he : ∀ j : Fin m, (e j).val=(j.val+v)%m)
    (x : Fin m → k) :
    (∀ s : ℕ, v≤s → s≤m →
      (∀ j, j.val<m-s ∨ m-v≤j.val → x j=0) →
      ∀ i, i.val<m-(s-v) → (longCyclicShift1237 e w).mulVec x i=0) ∧
    (∀ s : ℕ, s≤v →
      (∀ j, m-v≤j.val → j.val<m-s → x j=0) →
      ∀ i, i.val<v-s → (longCyclicShift1237 e w).mulVec x i=0) := by
  constructor
  · intro s hsv hsm hx i hi
    let j := e.symm i
    have hij : i.val = (j.val+v)%m := by simpa [j] using he j
    rw [long_cyclic_mul_apply1237]
    change w j * x j = 0
    by_cases h : m-v ≤ j.val
    · rw [hx j (Or.inr h),mul_zero]
    · rw [Nat.mod_eq_of_lt (by omega)] at hij
      rw [hx j (Or.inl (by omega)),mul_zero]
  · intro s hsv hx i hi
    let j := e.symm i
    have hjm : j.val<m := j.isLt
    have hij : i.val = (j.val+v)%m := by simpa [j] using he j
    rw [long_cyclic_mul_apply1237]
    change w j * x j = 0
    by_cases h : m-v ≤ j.val
    · rw [Nat.mod_eq_sub_mod (by omega : m ≤ j.val+v),
        Nat.mod_eq_of_lt (by omega)] at hij
      rw [hx j h (by omega),mul_zero]
    · rw [Nat.mod_eq_of_lt (by omega)] at hij
      omega

#print axioms long_cyclic_mul_apply1237
#print axioms long_cyclic_inj1237
#print axioms long_cyclic_tail1237
end RectangularH3.X2
