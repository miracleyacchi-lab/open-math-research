import ContactBordered

namespace RectangularH3.Contact
open scoped Matrix
variable {R H : Type*} [CommRing R] [IsDomain R] [Fintype H] [DecidableEq H]

theorem bordered_det_identity (A : Matrix H H R) (B : Matrix H Unit R)
    (C : Matrix Unit H R) (D : Matrix Unit Unit R) (ha : A.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det =
      (A.det • D - C * (A.adjugate * B)) () () := by
  let E : Matrix Unit Unit R := A.det • 1
  let L : Matrix (H ⊕ Unit) (H ⊕ Unit) R :=
    Matrix.fromBlocks 1 0 (-(C * A.adjugate)) E
  have hp : L * Matrix.fromBlocks A B C D =
      Matrix.fromBlocks A B 0 (A.det • D - C * (A.adjugate * B)) := by
    have hca : C * A.adjugate * A = A.det • C := by
      rw [Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
    unfold L E
    rw [Matrix.fromBlocks_multiply,Matrix.neg_mul,hca]
    simp [Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  have hl : L.det = A.det := by
    unfold L E
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul,Matrix.det_unique]
    simp
  have hd := congrArg Matrix.det hp
  rw [Matrix.det_mul,hl,Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique (A.det • D - C * (A.adjugate * B))] at hd
  exact mul_left_cancel₀ ha hd

theorem bordered_det_entries {I J : Type*} (A : Matrix H H R)
    (B : Matrix H J R) (C : Matrix I H R) (D : Matrix I J R) (ha : A.det ≠ 0) (i : I) (j : J) :
    (Matrix.fromBlocks A (fun k (_ : Unit) => B k j) (fun (_ : Unit) k => C i k)
      (fun (_ : Unit) (_ : Unit) => D i j)).det =
      (A.det • D - C * (A.adjugate * B)) i j :=
  bordered_det_identity A _ _ _ ha

#print axioms bordered_det_entries
end RectangularH3.Contact
