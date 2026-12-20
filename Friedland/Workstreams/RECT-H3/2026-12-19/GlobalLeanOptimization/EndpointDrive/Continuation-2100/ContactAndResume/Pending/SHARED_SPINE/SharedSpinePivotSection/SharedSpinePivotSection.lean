import SharedSpineRankPencil
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace RectangularH3.SharedSpine
open Matrix

/-- Denominator-free Schur equation from one vanishing bordered minor.
This is over a domain, hence applies directly to polynomial matrix entries. -/
theorem bordered_adjugate_relation {R n : Type*}
    [CommRing R] [IsDomain R] [Fintype n] [DecidableEq n]
    (B : Matrix n n R) (c : Matrix n Unit R) (d : Matrix Unit n R)
    (e : Matrix Unit Unit R) (hB : B.det ≠ 0)
    (hminor : (Matrix.fromBlocks B c d e).det = 0) :
    (B.det • e : Matrix Unit Unit R) = d * B.adjugate * c := by
  let L := Matrix.fromBlocks (1 : Matrix n n R) (0 : Matrix n Unit R)
    (-(d*B.adjugate)) (B.det • (1 : Matrix Unit Unit R))
  let A := Matrix.fromBlocks B c d e
  have hmul : L*A = Matrix.fromBlocks B c (0 : Matrix Unit n R)
      (B.det • e-d*B.adjugate*c) := by
    have hbottom : -(d*B.adjugate)*B + (B.det • (1 : Matrix Unit Unit R))*d = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.adjugate_mul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, neg_add_cancel]
    simp only [L,A,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,add_zero,
      hbottom, Matrix.smul_mul, Matrix.neg_mul, neg_add_eq_sub]
  have hprod := congrArg Matrix.det hmul
  rw [Matrix.det_mul, show A.det = 0 from hminor, mul_zero,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique] at hprod
  have h0 := (mul_eq_zero.mp hprod.symm).resolve_left hB
  ext i j
  cases i
  cases j
  have heq := sub_eq_zero.mp h0
  exact heq

/-- Pointwise bordered minors supply the entire bottom Schur relation on
one common block B; neither the pivot nor the underlying pencil varies
with the chosen row/column. -/
theorem all_bordered_adjugate_relation {R p q u : Type*}
    [CommRing R] [IsDomain R] [Fintype p] [DecidableEq p]
    (B : Matrix p p R) (C : Matrix p q R) (D : Matrix u p R) (E : Matrix u q R)
    (hB : B.det ≠ 0)
    (hminor : ∀ i j, (Matrix.fromBlocks B
      (fun k (_ : Unit) => C k j)
      (fun (_ : Unit) k => D i k) (fun (_ _ : Unit) => E i j)).det = 0) :
    (B.det • E : Matrix u q R) = D * B.adjugate * C := by
  ext i j
  have H := bordered_adjugate_relation B
    (fun k (_ : Unit) => C k j)
    (fun (_ : Unit) k => D i k) (fun (_ _ : Unit) => E i j) hB (hminor i j)
  exact congrFun (congrFun H ()) ()

/-- The polynomial kernel section with fixed free vector y. The formulas
are denominator-free and apply over the exact coefficient ring. -/
theorem pivot_kernel_section {R p q u : Type*}
    [CommRing R] [Fintype p] [DecidableEq p] [Fintype q]
    (B : Matrix p p R) (C : Matrix p q R) (D : Matrix u p R) (E : Matrix u q R)
    (hSchur : (B.det • E : Matrix u q R) = D*B.adjugate*C) (y : q → R) :
    let x := -(B.adjugate *ᵥ (C *ᵥ y))
    let z := B.det • y
    B *ᵥ x + C *ᵥ z = 0 ∧ D *ᵥ x + E *ᵥ z = 0 := by
  dsimp only
  constructor
  · rw [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, neg_add_cancel]
  · rw [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← hSchur, Matrix.smul_mulVec, neg_add_cancel]

#print axioms bordered_adjugate_relation
#print axioms all_bordered_adjugate_relation
#print axioms pivot_kernel_section
end RectangularH3.SharedSpine
