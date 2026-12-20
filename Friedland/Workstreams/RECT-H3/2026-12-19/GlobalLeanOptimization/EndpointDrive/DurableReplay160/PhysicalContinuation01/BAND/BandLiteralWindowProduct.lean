import BandPhysicalWindows
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND

open Matrix
open scoped BigOperators Matrix

/-- The retained contraction rows of the original BAND algorithm are the
literal first and second arms, omitting precisely the index zero of each.
No choice of Gaussian pivots is used in defining these rows. -/
def retainedArmRows {K : Type*} [Field K] {a b : Nat}
    (x : Fin a → K) (y : Fin b → K) :
    Matrix ({i : Fin a // i.val ≠ 0} ⊕ {j : Fin b // j.val ≠ 0})
      (Fin a × Fin b) K :=
  fun row p =>
    match row with
    | .inl i => if p.1 = i.val then y p.2 else 0
    | .inr j => if p.2 = j.val then x p.1 else 0

theorem retainedArmRows_left {K : Type*} [Field K] {a b : Nat}
    (x : Fin a → K) (y : Fin b → K) (v : Fin a × Fin b → K)
    (i : {i : Fin a // i.val ≠ 0}) :
    (retainedArmRows x y).mulVec v (.inl i) = ∑ j, y j * v (i.val,j) := by
  simp only [retainedArmRows, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.val]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem retainedArmRows_right {K : Type*} [Field K] {a b : Nat}
    (x : Fin a → K) (y : Fin b → K) (v : Fin a × Fin b → K)
    (j : {j : Fin b // j.val ≠ 0}) :
    (retainedArmRows x y).mulVec v (.inr j) = ∑ i, x i * v (i,j.val) := by
  simp only [retainedArmRows, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j.val]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem retained_arm_of_actual_conormal {K : Type*} [Field K] {a b c r : Nat}
    (x : Fin r → Fin a → K) (y : Fin r → Fin b → K) (z : Fin r → Fin c → K)
    (u : TensorIndex a b c → K)
    (h : ((tangentMatrix x y z)ᵀ).mulVec u = 0) (t : Fin r) :
    (retainedArmRows (x t) (y t)).mulVec
      (fun p => ∑ k, z t k * u (p.1,p.2,k)) = 0 := by
  funext s
  cases s with
  | inl i =>
    rw [retainedArmRows_left]
    have hi := congrFun h (t, .inl i.val)
    rw [literal_first_arm x y z u t i.val] at hi
    simpa only [Matrix.mulVec, Pi.zero_apply, Finset.mul_sum, mul_assoc] using hi
  | inr j =>
    rw [retainedArmRows_right]
    have hj := congrFun h (t, .inr (.inl j.val))
    rw [literal_second_arm x y z u t j.val] at hj
    simpa only [Matrix.mulVec, Pi.zero_apply, Finset.mul_sum, mul_assoc] using hj

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- The numerical window contains powers at precisely the same late mark
c+j in the actual tangent. If W is the exact live parametrization of those
weighted slices, its compressed equation is the original product C*W. -/
theorem literal_window_product_zero {d : Nat} (e : EndpointInput) (j : Nat)
    (hj : j < e.windowCount) (ht : e.c+j < e.r)
    (u : TensorIndex e.a e.b e.c → ZMod 1009)
    (hu : ((tangentMatrix e.coordX e.coordY e.coordZ)ᵀ).mulVec u = 0)
    (W : Matrix (Fin e.a × Fin e.b) (Fin d) (ZMod 1009)) (v : Fin d → ZMod 1009)
    (hW : W.mulVec v = fun p => ∑ k : Fin e.c,
      (if e.winStart j ≤ k.val ∧ k.val < e.winEnd j then
        (e.bandWeight j k.val : ZMod 1009) else 0) * u (p.1,p.2,k)) :
    let t : Fin e.r := ⟨e.c+j,ht⟩
    (retainedArmRows (e.coordX t) (e.coordY t) * W).mulVec v = 0 := by
  dsimp only
  rw [← Matrix.mulVec_mulVec, hW]
  simpa only [e.coordZ_on_window j hj ht] using
    retained_arm_of_actual_conormal e.coordX e.coordY e.coordZ u hu ⟨e.c+j,ht⟩

#print axioms retained_arm_of_actual_conormal
#print axioms literal_window_product_zero
end RectangularH3.LowDeficit.BAND
