import ContactPivotPolynomial

namespace RectangularH3.Contact
open scoped Matrix

variable {R H : Type*} [CommRing R] [IsDomain R] [Fintype H] [DecidableEq H]

/-- A vanishing bordered minor gives the denominator-cleared Schur
equation at the pivot. This calculation stays in the coefficient
domain; no fraction-field extensions or inverse evaluations. -/
theorem bordered_minor_schur (A : Matrix H H R) (B : Matrix H Unit R)
    (C : Matrix Unit H R) (D : Matrix Unit Unit R) (ha : A.det ≠ 0)
    (hz : (Matrix.fromBlocks A B C D).det = 0) :
    C * (A.adjugate * B) = A.det • D := by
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
  have hdet := congrArg Matrix.det hp
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_fromBlocks_zero₂₁] at hdet
  have hzero : (A.det • D - C * (A.adjugate * B)).det = 0 :=
    (mul_eq_zero.mp hdet.symm).resolve_left ha
  rw [Matrix.det_unique] at hzero
  ext i j
  cases i
  cases j
  exact (sub_eq_zero.mp hzero).symm

#print axioms bordered_minor_schur

theorem all_bordered_minors_schur {I J : Type*} (A : Matrix H H R)
    (B : Matrix H J R) (C : Matrix I H R) (D : Matrix I J R)
    (ha : A.det ≠ 0)
    (hz : ∀ i j, (Matrix.fromBlocks A
        (fun k (_ : Unit) => B k j) (fun (_ : Unit) k => C i k)
        (fun (_ : Unit) (_ : Unit) => D i j)).det = 0) :
    C * (A.adjugate * B) = A.det • D := by
  ext i j
  have h := bordered_minor_schur A
    (fun k (_ : Unit) => B k j) (fun (_ : Unit) k => C i k)
    (fun (_ : Unit) (_ : Unit) => D i j) ha (hz i j)
  exact congr_fun (congr_fun h ()) ()

#print axioms all_bordered_minors_schur
end RectangularH3.Contact
