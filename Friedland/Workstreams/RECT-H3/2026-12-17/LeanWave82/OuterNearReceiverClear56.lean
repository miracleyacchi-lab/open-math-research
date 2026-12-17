import OuterNearReceiverMinor54
import Mathlib.Tactic.Abel

namespace RectangularH3.PaperOuter44.Receiver
open Matrix Polynomial
open scoped Polynomial BigOperators

variable {K O R J : Type} [CommRing K] [Fintype O] [Fintype R]
    [DecidableEq O] [DecidableEq R]

def stack (A : Matrix O J K) (D : Matrix R J K) : Matrix (O ⊕ R) J K :=
  Matrix.of (Sum.elim A D)

def ownerShear (u : Matrix R O K) : Matrix (O ⊕ R) (O ⊕ R) K :=
  Matrix.of fun i j => match i,j with
    | .inl i,.inl j => if j=i then 1 else 0
    | .inr i,.inr j => if j=i then 1 else 0
    | .inr i,.inl j => -u i j
    | .inl _,.inr _ => 0

theorem shear_stack (u : Matrix R O K) (A : Matrix O J K) (D : Matrix R J K) :
    ownerShear u * stack A D = stack A (D-u*A) := by
  classical
  ext i j
  rcases i with i|i
  · simp [Matrix.mul_apply,Fintype.sum_sum_type,ownerShear,stack,ite_mul,Finset.sum_ite_eq']
    rfl
  · simp [Matrix.mul_apply,Fintype.sum_sum_type,ownerShear,stack,ite_mul,Finset.sum_ite_eq',
      sub_eq_add_neg,add_comm]
    rfl

theorem clearOwner_rows_direct (x : K) (u : Matrix R O K)
    (A0 A1 : Matrix O J K) (D : Matrix R J K) :
    ownerShear u * stack (A0+x • A1) (u*A0+x • D) =
      stack (A0+x • A1) (x • (D-u*A1)) := by
  rw [shear_stack, Matrix.mul_add, Matrix.mul_smul, smul_sub]
  congr 1
  abel

theorem lift_cleared_owner_rows {F : Type} [Field F] [Infinite F]
    (u : Matrix R O F[X]) (A0 A1 : Matrix O (O ⊕ R) F[X])
    (D : Matrix R (O ⊕ R) F[X])
    (hzero : ((stack (A0+(X : F[X]) • A1) (D-u*A1)).map (evalRingHom 0)).det ≠ 0)
    (extra : Finset F) :
    ∃ t : F, t≠0 ∧ t∉extra ∧
      ((stack (A0+(X : F[X]) • A1) (u*A0+(X : F[X]) • D)).map (evalRingHom t)).det ≠ 0 := by
  apply lift_normalized_minor
    (stack (A0+(X : F[X]) • A1) (u*A0+(X : F[X]) • D)) (ownerShear u)
    (stack (A0+(X : F[X]) • A1) (D-u*A1)) (Sum.elim (fun _ => 0) (fun _ => 1))
    _ hzero extra
  rw [clearOwner_rows_direct]
  apply Matrix.ext
  intro i j
  cases i <;> simp [stack] <;> rfl

#print axioms lift_cleared_owner_rows
end RectangularH3.PaperOuter44.Receiver
